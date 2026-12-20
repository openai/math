module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Pattern
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Spec
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets

/-!
# Kernel rigidity

Joint kernels of morphisms of (rational) grids are stable grids.
Key length argument: the kernel length ratio on a curve at positive
capacity is ≤ the ratio at every completing point, by cutting
and monotonicity. At critical width it equals that point's ratio.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet
open scoped Classical

variable {C : Sheet}

/-- Meets in the lattice of subobjects are computed on elements. -/
theorem Sheet.Ob.mem_meets_of_honest [C.Length] [C.Complete] [C.HonestMeets]
    (X : C.Ob) {ι : Sort*} {f : ι → C.Cut} {x : C.El} :
    x ∈ meets X.full f ↔ x ∈ X.full ∧ ∀ i, x ∈ f i := by
  refine ⟨fun h => ⟨meets_le_self X.full f h, fun i => meets_le X.full f i h⟩, ?_⟩
  rintro ⟨hx, hf⟩
  let g (i : ι) : Set.Iic X.full := ⟨X.full ⊓ f i, Set.mem_Iic.mpr inf_le_left⟩
  let v : Set.Iic X.full := ⟨meets X.full f, Set.mem_Iic.mpr (meets_le_self ..)⟩
  have h : IsGLB (Set.range g) v := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact Subtype.coe_le_coe.mp (le_inf (meets_le_self ..) (meets_le _ _ i))
    · intro y hy
      exact Subtype.coe_le_coe.mp (le_meets y.property
        (fun i => le_trans (Subtype.coe_le_coe.mpr (hy (Set.mem_range_self i))) inf_le_right))
  apply HonestMeets.le_intersection X _ v h x hx
  rintro _ ⟨i, rfl⟩
  exact ⟨hx, hf i⟩

namespace C05.Grid

variable {k : Kinds} {s : Shape k} {T : Tower}
variable {W : Grid T C} {m : ℝ} {U : Face → HMat ℕ → C.Cut}
variable {F P Q : Face} {A B : HMat ℕ} {w : Wall ℤ}

/-! ## Rigidity of lengths -/
section Length

variable [C.Length] [C.Linear KB]

private structure Rigid (W : Grid T C) (s : Shape k) (m : ℝ) : Prop
    extends W.Regular (s.dom false) where
  mass : 0 ≤ m
  cuts : W.Cuts (s.dom false)
  le {F : Face} {A : HMat ℕ} : s.Node F → s.Valid false A → (W.X F A).rk ≤ m * s.cap F A
  crit {F P : Face} {A : HMat ℕ} : s.Node F → s.Critical F P A → s.Valid false A → (W.res F P A).Iso

private theorem Rigid.profile (r : Rigid W s m) (hf : s.Node F) :
    s.CapProfile false (fun A => (W.X F A).rk) m F where
  mid := (r.lex hf).midpoint (r.wall hf)
  face := hf.face
  mass := r.mass
  nonneg _ _ := Ob.rk_nonneg _
  le _ := r.le hf

variable [HMat.RegionTheory]

private def q (s : Shape k) (W : Grid T C) (F : Face) (A : HMat ℕ) : ℝ :=
  (W.X F A).rk / s.cap F A

private theorem Rigid.point (r : Rigid W s m) (hp : s.Point P)
    (ha : s.Valid false A) (hb : s.Valid false B) : q s W P A = q s W P B := by
  have eq : (W.X P A).rk = (W.X P B).rk :=
    (r.profile hp.node).congr ha hb (hp.teq ha hb)
  rw [q, q, eq, hp.cap_const A B]

private theorem Rigid.critical (r : Rigid W s m) (hf : s.Node F)
    (c : s.Critical F P A) (ha : s.Valid false A) :
    q s W F A = q s W P s.I := by
  have eq := (r.crit hf c ha).rk_eq
  have on := r.res_on hf c.point.node c.refines ha
  rw [on.src, on.tgt] at eq
  rw [← r.point c.point ha (s.valid_self _), q, q, c.cap_eq A, eq]

omit [HMat.RegionTheory] in
private theorem slope_bound {a b c x y z : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : a = max (b-c) 0) (g : x / a ≤ y / b) (f : y ≤ x + z) : x / a ≤ z / c := by
  have ba : a = b-c := by rcases max_choice (b-c) 0 with h' | h' <;> linarith
  rw [div_le_div_iff₀ ha (show 0 < b by linarith)] at g
  rw [div_le_div_iff₀ ha hc]
  rw [show b = a+c by linarith] at g
  nlinarith

private theorem Rigid.bound (r : Rigid W s m) (hf : s.Curve F)
    (hp : s.Point (insert w F)) (hw : w ∉ F)
    (ha : s.Valid false A) (h : 0 < s.cap F A) :
    q s W F A ≤ q s W (insert w F) s.I := by
  have hs := hp.face.step' (Finset.mem_insert_self ..)
  have hb := ha.add hs.valid_wt
  rw [← r.point hp hb (s.valid_self _)]
  apply slope_bound h (hp.cap_pos _) _ ((r.profile hf.node).ratio_step ha hs)
  · have on := r.res_on hf.node hp.node (.of_subset (Finset.subset_insert ..)) hb
    have e := (W.res F (insert w F) (A+w.wt)).len_add_ker
    have hk := r.cuts.len_ker r.toLaws hf.node hp.node hw hs hb (hb.sub hs.valid_wt)
    rw [hk, on.src, add_sub_cancel_right] at e
    rw [← e, add_comm, ← on.tgt]
    exact add_le_add le_rfl (Arr.len_le_tgt _)
  · simpa using hp.face.cap_cut hw (A+w.wt)

private theorem Rigid.cross (r : Rigid W s m) (hf : s.Curve F)
    (hp : s.Point P) (fp : F ⊆ P) (hq : s.Point (insert w F)) (hw : w ∉ F) :
    q s W P s.I ≤ q s W (insert w F) s.I := by
  have cp : s.Critical F P P.cost := ⟨hp, fp, .refl ..⟩
  have ha := hp.face.valid_cost
  rw [← r.critical hf.node cp ha]
  exact r.bound hf hq hw ha cp.cap_pos

private theorem Rigid.constant (r : Rigid W s m) (hp : s.Point P) (hq : s.Point Q) :
    q s W P s.I = q s W Q s.I := by
  refine hp.exchange hq (Finset.empty_subset _) (Finset.empty_subset _)
    (R := fun Q => q s W P s.I = q s W Q s.I) rfl ?_
  intro G v w hg _ hv hw h1 h2 e
  exact e.trans (le_antisymm
    (r.cross hg h1 (Finset.subset_insert ..) h2 hw)
    (r.cross hg h2 (Finset.subset_insert ..) h1 hv))

private theorem Rigid.grid (r : Rigid W s m) : ∃ m', W.IsGrid s false m' := by
  obtain ⟨P, hp, -⟩ := s.exists_point
  refine ⟨q s W P s.I, r.toRegular, r.cuts, ?_⟩
  intro F A hf ha
  rcases (hf.face.cap_nonneg A).eq_or_lt with e | pos
  · rw [← e, mul_zero]
    exact (r.profile hf).eq_zero ha e.symm
  · obtain ⟨Q, c⟩ := hf.face.exists_critical ha pos
    rw [r.constant hp c.point, ← r.critical hf c ha, q, div_mul_cancel₀ _ pos.ne']

end Length

/-! ## Joint kernels -/

variable {ι : Sort*} {Z : ι → Grid T C} {f : ι → Face → HMat ℕ → C.Arr} {n : ι → ℝ}

private def Joint (W : Grid T C) (D : GridDom) (U : Face → HMat ℕ → C.Cut)
    (f : ι → Face → HMat ℕ → C.Arr) : Prop :=
  ∀ ⦃F A⦄, D.Node F → D.Valid A → ∀ x,
    x ∈ U F A ↔ x ∈ (W.X F A).full ∧ ∀ i, f i F A x = 0

namespace Joint

variable {D : GridDom}

private theorem le (j : Joint W D U f) (hf : D.Node F) (ha : D.Valid A) :
    U F A ≤ (W.X F A).full :=
  fun _ hx => ((j hf ha _).mp hx).1

private theorem stable (j : Joint W D U f) (d : D.Closed) (t : W.Typed D)
    (h : ∀ i, W.Hom D (Z i) (f i)) : W.Stable D U where
  le := j.le
  map he := by
    rw [Arr.map_le_iff]
    intro x hx
    refine (j he.tgtF (he.tgtA d) _).mpr ⟨(t he).apply_mem x, fun i => ?_⟩
    rw [← Arr.comp_apply, (h i).comm he, Arr.comp_apply,
      ((j he.srcF he.srcA x).mp hx).2 i, map_zero]

variable [C.Reg]

private theorem zero (j : Joint W D U f) (hf : D.Node F) (ha : D.Valid A)
    (x : C.El) (i : ι) : f i F A (W.incl U F A x) = 0 := by
  have hx := (W.incl U F A).apply_mem_im x
  rw [incl, Ob.im_incl (j.le hf ha)] at hx
  exact ((j hf ha _).mp hx).2 i

private theorem lift (j : Joint W D U f) (hf : D.Node F) (ha : D.Valid A)
    {x : C.El} (hx : x ∈ (W.X F A).full) (hz : ∀ i, f i F A x = 0) :
    ∃ y ∈ ((W.sub U).X F A).full, W.incl U F A y = x := by
  have h := (j hf ha x).mpr ⟨hx, hz⟩
  rw [← Ob.im_incl (j.le hf ha), Arr.mem_im, Ob.src_incl] at h
  exact h

private theorem rigLex (j : Joint W (s.dom false) U f)
    (t : W.Typed (s.dom false)) (l : W.RigLex s false)
    (z : ∀ i, (Z i).Typed (s.dom false)) (lz : ∀ i, (Z i).RigLex s false)
    (h : ∀ i, W.Hom (s.dom false) (Z i) (f i)) :
    (W.sub U).RigLex s false := by
  intro F A p hf ha hp
  have v := (j.stable (s.dom_closed _) t h).incl t
  have s' := t.sub U
  obtain ⟨mono, ex⟩ := l hf ha hp
  obtain ⟨hn, hb⟩ := hp.target hf ha
  have cl := hp.left_comm hf ha s' t v
  have cr := hp.right_comm hf ha s' t v
  have xl := hp.left_on hf ha s'
  have xr := hp.right_on hf ha s'
  have ym := hp.middle_on hf ha v
  constructor
  · have m := mono.comp (incl_mono W U F A)
      ((v.on hf ha).tgt.trans (hp.left_on hf ha t).src.symm)
    rw [← cl] at m
    exact m.of_comp
  apply Exact.of_el (xl.tgt.trans xr.src.symm)
  · intro x _
    apply Arr.mono_iff.mp (incl_mono W U (p.tgtF F) (p.tgtA A))
    · rw [(v.on hn hb).src]
      exact xr.apply_mem _
    rw [← Arr.comp_apply, cr, Arr.comp_apply,
      ← Arr.comp_apply (p.middle ..), cl, Arr.comp_apply]
    exact ex.apply_apply _
  · intro x hx hz
    have xm : p.middle F A (W.incl U) x ∈ (p.right W F A).src.full := by
      rw [(hp.right_on hf ha t).src]
      exact ym.apply_mem x
    obtain ⟨y, hy, e⟩ := ex.lift xm
      (by rw [← Arr.comp_apply, ← cr, Arr.comp_apply, hz, map_zero])
    rw [(hp.left_on hf ha t).src] at hy
    have zy (i : ι) : f i F A y = 0 := by
      apply Arr.mono_iff.mp (lz i hf ha hp).1
      · rw [(hp.left_on hf ha (z i)).src]
        exact ((h i).on hf ha).apply_mem y
      rw [← Arr.comp_apply, ← hp.left_comm hf ha t (z i) (h i), Arr.comp_apply, e]
      exact hp.middle_zero ha
        (fun _ hc => ((h i).on hf hc).src.trans (v.on hf hc).tgt.symm)
        (fun _ hc w => j.zero hf hc w i) x
    obtain ⟨a, ha', rfl⟩ := j.lift hf ha hy zy
    refine ⟨a, by rwa [xl.src], ?_⟩
    apply (hp.middle_mono (f := W.incl U) ha (fun _ _ => incl_mono ..)).inj
    · rw [ym.src]
      exact xl.apply_mem _
    · rwa [ym.src, ← xr.src]
    · rw [← Arr.comp_apply, cl, Arr.comp_apply, e]

private theorem iso (j : Joint W D U f)
    (d : D.Closed) (t : W.Typed D) (z : ∀ i, (Z i).Typed D)
    (h : ∀ i, W.Hom D (Z i) (f i)) {e : Edge T} (a : D.Active e)
    (w : (W.arrow e).Iso) (r : ∀ i, ((Z i).arrow e).Iso) :
    ((W.sub U).arrow e).Iso := by
  have v := (j.stable d t h).incl t
  have n := t.sub U a
  have src := v.on a.srcF a.srcA
  have tgt := v.on a.tgtF (a.tgtA d)
  constructor
  · have m := w.mono.comp (incl_mono ..) (src.tgt.trans (t a).src.symm)
    rw [← v.comm a] at m
    exact m.of_comp
  · rw [Arr.epi_iff]
    intro x hx
    obtain ⟨y, hy, e'⟩ := Arr.epi_iff.mp w.epi (by rw [(t a).tgt]; exact tgt.apply_mem x)
    have zy (i : ι) : f i e.srcF e.srcA y = 0 := by
      apply Arr.mono_iff.mp (r i).mono
      · rw [(z i a).src]
        exact ((h i).on a.srcF a.srcA).apply_mem y
      rw [← Arr.comp_apply, ← (h i).comm a, Arr.comp_apply, e']
      exact j.zero a.tgtF (a.tgtA d) x i
    rw [(t a).src] at hy
    obtain ⟨b, hb, rfl⟩ := j.lift a.srcF a.srcA hy zy
    refine ⟨b, by rwa [n.src], ?_⟩
    apply (incl_mono W U e.tgtF e.tgtA).inj
    · rw [tgt.src]
      exact n.apply_mem _
    · rwa [tgt.src, ← n.tgt]
    · rw [← Arr.comp_apply, v.comm a, Arr.comp_apply, e']

end Joint

theorem KillsMembers.sub [C.Reg] {D : GridDom} (k : W.KillsMembers D)
    (d : D.Closed) (t : W.Typed D) (u : W.Stable D U) :
    (W.sub U).KillsMembers D := by
  intro F A v hf ha hs hm x
  apply Arr.mono_iff.mp (incl_mono W U F (A+v.wt))
  · rw [((u.incl t).on hf (d.wall.step ha hs)).src]
    exact ((t.sub U).d hf ha hs).apply_mem _
  rw [← Arr.comp_apply, (u.incl t).d hf ha hs, Arr.comp_apply, k hf ha hs hm]

variable [C.Reg] [C.Linear KB] [C.Length] [T.BasicLaws] [HMat.RegionTheory]

/-- Joint kernel rigidity by membership. -/
theorem IsGrid.stableGrid_of_joint [C.Ranked]
    (g : W.IsGrid s false m)
    (z : ∀ i, (Z i).IsGrid s false (n i))
    (h : ∀ i, W.Hom (s.dom false) (Z i) (f i))
    (j : ∀ ⦃F A⦄, s.Node F → s.Valid false A → ∀ x,
      x ∈ U F A ↔ x ∈ (W.X F A).full ∧ ∀ i, f i F A x = 0) :
    ∃ m', W.StableGrid s false m' U := by
  change Joint W (s.dom false) U f at j
  have d := s.dom_closed false
  have u := j.stable d g.typed h
  have l := j.rigLex g.typed g.rigLex (fun i => (z i).typed) (fun i => (z i).rigLex) h
  have r : Rigid (W.sub U) s m := by
    refine ⟨l.regular (g.toLaws.sub d u) (g.killsMembers.sub d g.typed u),
      g.mass_nonneg, l.cuts, ?_, ?_⟩
    · intro F A hf ha
      rw [sub_X, Ob.rk_sub (u.le hf ha), ← g.rk hf ha]
      exact OAI.NumberTheory.HeckeWeil.AR.len_mono (u.le hf ha)
    · intro F P A hf c ha
      exact j.iso d g.typed (fun i => (z i).typed) h
        (.res hf c.point.node c.refines ha)
        (g.res_iso_node c hf ha) (fun i => (z i).res_iso_node c hf ha)
  obtain ⟨m', sub⟩ := r.grid
  exact ⟨m', u, sub⟩

theorem IsGrid.stableGrid_joint [C.Complete] [C.HonestMeets]
    (g : W.IsGrid s false m)
    (z : ∀ i, (Z i).IsGrid s false (n i))
    (h : ∀ i, W.Hom (s.dom false) (Z i) (f i)) :
    ∃ m', W.StableGrid s false m'
      (fun F A => meets (W.X F A).full fun i => (f i F A).ker) := by
  apply g.stableGrid_of_joint z h
  intro F A hf ha x
  rw [Ob.mem_meets_of_honest]
  exact and_congr_right fun hx => forall_congr' fun i => by
    rw [Arr.mem_ker, ((h i).on hf ha).src, and_iff_right hx]

theorem Hom.stableGrid_ker [C.Ranked] {Z : Grid T C}
    {f : Face → HMat ℕ → C.Arr} {n : ℝ}
    (h : W.Hom (s.dom false) Z f)
    (g : W.IsGrid s false m)
    (z : Z.IsGrid s false n) :
    ∃ m', W.StableGrid s false m' (fun F A => (f F A).ker) := by
  apply g.stableGrid_of_joint (fun _ : Unit => z) (fun _ => h)
  intro F A hf ha x
  rw [Arr.mem_ker, (h.on hf ha).src, forall_const]

end C05.Grid
end OAI.NumberTheory.BSD.RADCOM
