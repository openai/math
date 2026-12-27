module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

open CategoryTheory

variable {P : Config} {a b c d : Test P} {i j : ℕ}

namespace Test

lemma Rem.leaf (h : a.Rem b j) : b.Leaf j := by
  change j ∈ b.face ∧ j ≠ b.center
  rw [h.face,h.center]
  exact ⟨Finset.mem_insert_self .., Ne.symm (ne_of_mem_of_not_mem a.mem h.fresh)⟩

lemma setF_restrict (f : a.Restrict b) (j : ℕ) :
    (a.setF j).Restrict (b.setF j) := by
  refine ⟨f.sub,f.center,fun i hi => ?_⟩
  rw [setF_wind,setF_wind]
  split
  · exact le_rfl
  · exact f.wind hi

lemma Direct.setF (h : a.Direct b j) (i : ℕ) :
    (a.setF i).Direct (b.setF i) j := by
  refine ⟨⟨h.fresh,h.face,h.center,fun u hu => ?_⟩,?_⟩
  · rw [setF_wind,setF_wind]
    split
    · rfl
    · exact h.wind hu
  · simp [h.win]


lemma setF_comm (a : Test P) (i j : ℕ) :
    (a.setF i).setF j = (a.setF j).setF i := by
  apply Subtype.ext
  apply P3.Stars.Aster.ext
  · rfl
  · rfl
  · funext u _
    change ((a.setF i).setF j).wind u = ((a.setF j).setF i).wind u
    simp only [setF_wind]
    split <;> split <;> rfl

lemma Rem.diamond (h : b.Rem d j) (g : c.Rem d i) (ne : i ≠ j) :
    ∃ a : Test P, a.Rem b i ∧ a.Rem c j := by
  have hfi := h.face
  have gfi := g.face
  have lb : b.Leaf i :=
    ⟨(Finset.mem_insert.mp (hfi ▸ g.leaf.1)).resolve_left ne,
     fun e => g.leaf.2 (e.trans h.center.symm)⟩
  have lc : c.Leaf j :=
    ⟨(Finset.mem_insert.mp (gfi ▸ h.leaf.1)).resolve_left ne.symm,
     fun e => h.leaf.2 (e.trans g.center.symm)⟩
  let a := b.erase lb
  have f : a.Rem b i := erase_rem lb (by rw [← h.wind lb]; exact g.le_win)
  have fj : j ∉ a.face := fun hj => h.fresh (f.restrict.sub hj)
  have center : c.center = a.center := g.center.symm.trans h.center

  have cf : c.face = insert j a.face := by
    have e : insert i c.face = insert i (insert j a.face) := by
      rw [Finset.insert_comm, ← f.face, ← hfi, ← gfi]
    have fi : i ∉ insert j a.face := by simp [ne,f.fresh]
    rw [← Finset.erase_insert g.fresh, e, Finset.erase_insert fi]
  refine ⟨a,f,⟨fj,cf,center,fun u hu => ?_⟩,?_⟩
  · have hu' : c.Leaf u := ⟨cf.ge (Finset.mem_insert_of_mem hu.1),
      fun e => hu.2 (e.trans center)⟩
    rw [← g.wind hu', h.wind (f.restrict.leaf hu), f.wind hu]
  · rw [← g.wind lc]; exact h.le_win

end Test


namespace Sys
variable {C : Type*} [Category* C] (X : Sys P C)

/-- Tab through a leaf, on the star with the leaf. -/
def tab (h : a.Rem b j) : X.obj b ⟶ X.obj b :=
  X.rm h ≫ X.arr h.le

namespace Laws
variable [Preadditive C] {X} (l : X.Laws)
include l

@[reassoc] lemma arr_rm (h : a.Rem b j) :
    X.arr h.le ≫ X.rm h = 𝟙 _ := by
  rw [rm,l.toLaws.arr_arr_assoc,l.section_direct]

@[reassoc] lemma rm_restrict (h : a.Rem b j) (h' : c.Rem d j)
    (f : a.Restrict c) (g : b.Restrict d) :
    X.rm h ≫ X.arr f.le = X.arr g.le ≫ X.rm h' := by
  rw [rm,rm,Category.assoc,
      l.direct_arr h.direct h'.direct _ (Test.setF_restrict g j).le f.center,
      l.toLaws.arr_arr_assoc,l.toLaws.arr_arr_assoc]

private lemma two {s : Test P}
    (f : a.Rem b i) (h : b.Rem d j)
    (k : (b.setF i).Direct s j) (g : (d.setF j).Shrink s) :
    X.rm h ≫ X.rm f =
      X.arr (h.shrink.le.trans g.le) ≫ X.direct k ≫ X.direct f.direct := by
  rw [rm,rm,Category.assoc,l.direct_arr_assoc h.direct k _ g.le rfl,
      l.toLaws.arr_arr_assoc]

omit l in
private lemma two_ok (f : a.Rem b i) (h : b.Rem d j) :
    (b.setF i).Direct ((d.setF j).setF i) j ∧
    (d.setF j).Shrink ((d.setF j).setF i) := by
  refine ⟨h.direct.setF i, Test.setF_shrink _ ?_⟩
  rw [Test.setF_wind, h.wind f.leaf]
  split
  · exact le_rfl
  · exact f.le_win

@[reassoc] lemma rm_comm (f : a.Rem b i) (h : b.Rem d j)
    (e : a.Rem c j) (g : c.Rem d i) :
    X.rm h ≫ X.rm f = X.rm g ≫ X.rm e := by
  obtain ⟨k,u⟩ := two_ok f h
  have h' := two_ok e g
  rw [d.setF_comm] at h'
  rw [l.two f h k u, l.two e g h'.1 h'.2]
  rw [l.direct_comm e.direct k f.direct h'.1]

@[reassoc] lemma arr_tab (h : a.Rem b j) : X.arr h.le ≫ X.tab h = X.arr h.le := by
  rw [tab,l.arr_rm_assoc]

@[reassoc] lemma tab_rm (h : a.Rem b j) : X.tab h ≫ X.rm h = X.rm h := by
  rw [tab,Category.assoc,l.arr_rm,Category.comp_id]

@[reassoc] lemma tab_idem (h : a.Rem b j) : X.tab h ≫ X.tab h = X.tab h :=
  l.tab_rm_assoc h _

@[reassoc] lemma tab_comm (h : b.Rem d j) (g : c.Rem d i) (ne : i ≠ j) :
    X.tab h ≫ X.tab g = X.tab g ≫ X.tab h := by
  obtain ⟨a,f,e⟩ := h.diamond g ne
  rw [tab,tab,Category.assoc, ← l.rm_restrict_assoc f g e.restrict h.restrict,
      l.rm_comm_assoc f h e g, Category.assoc (X.rm g) (X.arr _),
      ← l.rm_restrict_assoc e h f.restrict g.restrict,
      l.toLaws.arr_arr,l.toLaws.arr_arr]


section Cell

variable {k : ℕ} {n : ℤ} {r : Center n}

omit l in
lemma factor_eq (h : (P.cell k n r).Leaf j) :
    X.factor k n r j = 𝟙 _ - X.tab (Test.erase_rem h (P.F_window k)) := by
  rw [factor, _root_.dite_eq_left h]; rfl

@[reassoc] lemma tab_factor (h : (P.cell k n r).Leaf j) :
    X.tab (Test.erase_rem h (P.F_window k)) ≫ X.factor k n r j = 0 := by
  rw [factor_eq h,Preadditive.comp_sub,Category.comp_id,l.tab_idem,sub_self]

@[reassoc] lemma factor_tab (h : (P.cell k n r).Leaf j) :
    X.factor k n r j ≫ X.tab (Test.erase_rem h (P.F_window k)) = 0 := by
  rw [factor_eq h,Preadditive.sub_comp,Category.id_comp,l.tab_idem,sub_self]

@[reassoc] lemma tab_factor_comm (h : (P.cell k n r).Leaf j) (i : ℕ) :
    X.tab (Test.erase_rem h (P.F_window k)) ≫ X.factor k n r i =
      X.factor k n r i ≫ X.tab (Test.erase_rem h (P.F_window k)) := by
  obtain rfl|ne := eq_or_ne i j
  · rw [l.tab_factor, l.factor_tab]
  by_cases g : (P.cell k n r).Leaf i
  · rw [factor_eq g,Preadditive.sub_comp,Preadditive.comp_sub,
        Category.id_comp,Category.comp_id,l.tab_comm _ _ ne]
  · rw [factor,_root_.dite_eq_right g,Category.id_comp,Category.comp_id]

@[reassoc] lemma tab_factors_comm (h : (P.cell k n r).Leaf j) (p : ℕ) :
    X.tab (Test.erase_rem h (P.F_window k)) ≫ X.factors k n r p =
      X.factors k n r p ≫ X.tab (Test.erase_rem h (P.F_window k)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [factors,← Category.assoc,ih,Category.assoc,l.tab_factor_comm,Category.assoc]

@[reassoc] lemma tab_factors (h : (P.cell k n r).Leaf j) (p : ℕ) (hp : j < p) :
    X.tab (Test.erase_rem h (P.F_window k)) ≫ X.factors k n r p = 0 := by
  induction p with
  | zero => omega
  | succ p ih =>
    obtain rfl|ne := eq_or_ne p j

    · rw [factors,l.tab_factors_comm_assoc,l.tab_factor,Limits.comp_zero]
    · rw [factors,← Category.assoc,ih (by omega),Limits.zero_comp]

@[reassoc] lemma tab_residual (h : (P.cell k n r).Leaf j) :
    X.tab (Test.erase_rem h (P.F_window k)) ≫ X.residual k n r = 0 :=
  l.tab_factors h _ (Finset.mem_range.mp h.1)

@[reassoc] lemma residual_tab (h : (P.cell k n r).Leaf j) :
    X.residual k n r ≫ X.tab (Test.erase_rem h (P.F_window k)) = 0 :=
  (l.tab_factors_comm h _).symm.trans (l.tab_residual h)


@[reassoc] lemma tab_square (h : a.Rem b j) (h' : c.Rem d j)
    (f : a.Restrict c) (g : b.Restrict d) :
    X.tab h ≫ X.arr g.le = X.arr g.le ≫ X.tab h' := by
  rw [tab,tab,← l.rm_restrict_assoc h h' f g,Category.assoc,
      l.toLaws.arr_arr,l.toLaws.arr_arr]

lemma tab_erase (h : a.Rem b j) :
    X.tab h = X.tab (Test.erase_rem h.leaf h.le_win) := by
  simpa only [l.arr_refl,Category.comp_id,Category.id_comp] using
    l.tab_square h (Test.erase_rem h.leaf h.le_win)
      ⟨fun i hi => Finset.mem_erase.mpr
         ⟨ne_of_mem_of_not_mem hi h.fresh, h.restrict.sub hi⟩,
       h.center.symm,h.restrict.wind⟩ (.refl b)


@[reassoc] lemma insert_residual (h : a.Rem (P.cell k n r) j) :
    X.arr h.le ≫ X.residual k n r = 0 := by
  rw [← l.arr_tab h,l.tab_erase h,Category.assoc,l.tab_residual,Limits.comp_zero]


@[reassoc] lemma residual_rm (h : a.Rem (P.cell k n r) j) :
    X.residual k n r ≫ X.rm h = 0 := by
  rw [← l.tab_rm h,l.tab_erase h,l.residual_tab_assoc]
  simp

omit l in
lemma residual_pre {T : C} (x : T ⟶ X.cell k n r)
    (h : ∀ j (hj : (P.cell k n r).Leaf j),
      x ≫ X.rm (Test.erase_rem hj (P.F_window k)) = 0) :
    x ≫ X.residual k n r = x := by
  suffices ∀ p, x ≫ X.factors k n r p = x from this _
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [factors,← Category.assoc,ih]
    by_cases hp : (P.cell k n r).Leaf p
    · rw [factor_eq hp,Preadditive.comp_sub,Category.comp_id,tab,
          ← Category.assoc,h,Limits.zero_comp,sub_zero]
    · rw [factor,_root_.dite_eq_right hp,Category.comp_id]

omit l in
lemma residual_post {T : C} (x : X.cell k n r ⟶ T)
    (h : ∀ j (hj : (P.cell k n r).Leaf j),
      X.arr (Test.erase_rem hj (P.F_window k)).le ≫ x = 0) :
    X.residual k n r ≫ x = x := by
  suffices ∀ p, X.factors k n r p ≫ x = x from this _
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [factors, Category.assoc]
    by_cases hp : (P.cell k n r).Leaf p
    · rw [factor_eq hp,Preadditive.sub_comp,Category.id_comp,tab,
          Category.assoc,h,Limits.comp_zero,sub_zero,ih]
    · rw [factor,_root_.dite_eq_right hp,Category.id_comp,ih]


@[reassoc] lemma residual_idem (k n r) :
    X.residual k n r ≫ X.residual k n r = X.residual k n r :=
  residual_pre _ (fun _ _ => l.residual_rm _)

end Cell

open Relay

omit l in
lemma zone_mono {I J : Face} {r : ℕ} (hr : r ∈ I) (sub : I ⊆ J) :
    P.zone J r ⊆ P.zone I r :=
  fun _ ht => ⟨chamber_restrict ht.1 sub hr, spanCut_restrict sub ht.2⟩

@[reassoc] lemma zone_direct (h : a.Direct b j) :
    X.cut b (P.zone b.face b.center) ≫ X.direct h =
      X.direct h ≫ X.cut a (P.zone a.face a.center) := by
  rw [h.center,l.direct_cut h (P.sector_zone ..)]
  congr 1
  refine l.toLaws.cut_congr (P.sector_zone ..)
    ((P.sector_zone ..).mono h.restrict.sub) (fun t ht => ?_)
  refine ⟨fun h' => zone_mono a.mem h.restrict.sub h', fun h' => ?_⟩
  have w := ht j h.rem.leaf
  rw [h.win,h.center] at w
  obtain ⟨lo,hi⟩ := (P.F_spec _ w).1
  have ad : SharedCat.Adds j a.face b.face := by
    rw [h.face]; exact .of_notMem h.fresh
  have ch := chamber_add h'.1 ad (.inl (by linarith [P.min_le]))
  exact ⟨ch,(spanCut_add ad ch a.mem (by linarith)).mpr h'.2⟩


@[reassoc] lemma zone_rm (h : a.Rem b j) :
    X.cut b (P.zone b.face b.center) ≫ X.rm h =
      X.rm h ≫ X.cut a (P.zone a.face a.center) := by
  rw [rm,l.toLaws.cut_arr_assoc _ (P.sector_zone ..),Category.assoc]
  exact congrArg (_ ≫ ·) (l.zone_direct h.direct)


@[reassoc] lemma zone_tab_zone (h : a.Rem b j) :
    X.cut b (P.zone b.face b.center) ≫
      X.tab h ≫ X.cut b (P.zone b.face b.center) =
        X.tab h ≫ X.cut b (P.zone b.face b.center) := by
  rw [tab,Category.assoc,l.zone_rm_assoc,l.toLaws.cut_arr_assoc _ (P.sector_zone ..),
      h.center]
  congr 2
  exact (l.toLaws.proj b).comp_of_superset (P.sector_zone ..)
    ((P.sector_zone ..).mono h.restrict.sub) (zone_mono a.mem h.restrict.sub)

variable (k : ℕ) (n : ℤ) (r : Center n)

@[reassoc] lemma zone_idem : X.zone k n r ≫ X.zone k n r = X.zone k n r :=
  l.toLaws.cut_idem (P.sector_zone ..)

@[reassoc] lemma zone_factor_zone (j : ℕ) :
    X.zone k n r ≫ X.factor k n r j ≫ X.zone k n r =
      X.factor k n r j ≫ X.zone k n r := by
  by_cases h : (P.cell k n r).Leaf j
  · rw [factor_eq h,Preadditive.sub_comp,Category.id_comp,
        Preadditive.comp_sub,l.zone_idem]
    exact congrArg (_ - ·) (l.zone_tab_zone _)
  · rw [factor,_root_.dite_eq_right h,Category.id_comp,l.zone_idem]


lemma zone_factors_zone (p : ℕ) :
    X.zone k n r ≫ X.factors k n r p ≫ X.zone k n r =
      X.factors k n r p ≫ X.zone k n r := by
  induction p with
  | zero => simp [l.zone_idem]
  | succ p ih =>
    rw [factors,Category.assoc,← l.zone_factor_zone k n r p]
    simpa only [Category.assoc] using
      congrArg (· ≫ X.factor k n r p ≫ X.zone k n r) ih

@[reassoc] lemma zone_active : X.zone k n r ≫ X.active k n r = X.active k n r :=
  l.zone_factors_zone ..

@[reassoc] lemma active_zone : X.active k n r ≫ X.zone k n r = X.active k n r := by
  rw [active,Category.assoc,l.zone_idem]

@[reassoc] lemma residual_active :
    X.residual k n r ≫ X.active k n r = X.active k n r :=
  l.residual_idem_assoc ..

@[reassoc] lemma active_rm (h : a.Rem (P.cell k n r) j) :
    X.active k n r ≫ X.rm h = 0 := by
  rw [active, Category.assoc]
  change _ ≫ (X.cut _ (P.zone (P.cell k n r).face (P.cell k n r).center)) ≫ _ = _
  rw [l.zone_rm,l.residual_rm_assoc]
  simp

@[reassoc] lemma active_residual :
    X.active k n r ≫ X.residual k n r = X.active k n r :=
  residual_pre _ (fun _ _ => l.active_rm _ _ _ _)

@[reassoc] lemma active_idem :
    X.active k n r ≫ X.active k n r = X.active k n r :=
  (l.active_residual_assoc ..).trans (l.active_zone ..)

end Laws
end Sys
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
