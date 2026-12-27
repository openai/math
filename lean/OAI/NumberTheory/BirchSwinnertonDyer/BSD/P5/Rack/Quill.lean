module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Harvest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.CubeRack.Ballast


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack

open CategoryTheory P3.Stars P4 P4.Slice.Test Depth Depth.RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Finset

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {r : Rack} {a b : Test r} {M : Type} {W : M → Window}
variable {X : Pond r.domain W C} {β : ℝ} (q : Aquifer β X)
variable {J : Type} {j : J → ℝ}

namespace Aquifer

/-- On simultaneous parent star (a):
estimate if the degree-zero resets fix `f` while the others kill it. -/
private theorem rank_fixed [Fintype J] [RankAdd C]
    (H : Harvest a j)
    (g : b.Sprout a)
    (out : ∀ i, j i ∉ b.face)
    (cover : ∀ k ∈ a.face, k ∉ b.face → ∃ i, j i = k)
    (v : J → Spring β)
    (wide : ∀ i, (v i).w = a.wind (j i))
    {S} (hs : IsSector b.face S)
    (d : J → ℕ)
    (f : X.obj a ⟶ X.obj a)
    (cut : X.cut a S ≫ f = f)
    (pre : ∀ i, q.reset _ _ (H.leaf i) (wide i).le ≫ f = if d i = 0 then f else 0) :
    rk f ≤ rk (X.cut b S) * ∏ i : {i // d i ≠ 0}, ((v i).w.mass / β - 1) := by
  -- Commute degree-zero removals to the start; omit these spokes
  -- using the simultaneous activation factorization.
  have H₀ : Harvest a (fun i : {i // d i = 0} => j i) :=
    ⟨fun _ => H.leaf _,H.inj.comp Subtype.val_injective⟩
  let c := H₀.base
  have gc : b.Sprout c :=
    ⟨fun _ hk => (H₀.mem_base _).mpr ⟨g.sub hk,by
      rintro ⟨i,rfl⟩; exact out _ hk⟩,fun _ hk => g.wind hk⟩
  have hc := H₀.sprout
  obtain ⟨f₀,ef,_⟩ := q.out (fun i : {i // d i = 0} => v i) H₀ (fun _ => (wide _).le)
  let z := X.arr hc.le ≫ f
  have eq : f₀ ≫ z = f := by
    rw [← Category.assoc,ef]
    exact nprod_post _ fun i _ => (pre i).trans (_root_.ite_eq_left i.property)
  rw [← eq]; refine (rk_comp_le_right ..).trans ?_
  -- Precompose with simultaneous complement for the positive degrees.
  let I := {i // d i ≠ 0}
  have leaf (i : I) : c.Leaf (j i) :=
    Test.leaf_iff.mpr ⟨(H₀.mem_base _).mpr
      ⟨(H.leaf _).1,fun ⟨u,e⟩ => i.property (H.inj e ▸ u.property)⟩,
      (Test.leaf_iff.mp (H.leaf _)).2⟩
  let t (i : I) := (v i).atRoot r (j i)
  have ok (i : I) : (t i).Ok Spring.w c :=
    (v i).ok (leaf i) (wide i).le
  have apart : Pairwise (fun i k => (t i).Apart (t k)) :=
    fun i k ne => ⟨H.inj.ne (Subtype.val_injective.ne ne),
      (Test.leaf_iff.mp (H.leaf k)).2.symm,(Test.leaf_iff.mp (H.leaf i)).2.symm⟩
  have cv : ∀ k ∈ c.face, k ∉ b.face → ∃ i, (t i).j = k := by
    intro k hk ne
    obtain ⟨i,rfl⟩ := cover k (hc.sub hk) ne
    exact ⟨⟨i,fun e => H₀.outside ⟨_,e⟩ hk⟩,rfl⟩
  let P : End (X.obj c) :=
    nprod (M := End _) univ (fun i => 𝟙 _ - Ticket.reset q.pond (ok i))
  have fix : P ≫ z = z := nprod_post _ fun i _ => by
    change (𝟙 (X.obj c) - Ticket.reset q.pond (ok i)) ≫ z = z
    rw [Preadditive.sub_comp, Category.id_comp]
    have o := (v i).ok (H.leaf i) (wide i).le
    have sq : Ticket.reset q.pond (ok i) ≫ X.arr hc.le =
        X.arr hc.le ≫ q.reset _ _ (H.leaf i) (wide i).le :=
      Ticket.reset_arr q.laws (ok i) o hc.restrict
    dsimp only [z]
    rw [← Category.assoc _ _ f,sq,Category.assoc,pre,_root_.ite_eq_right i.property,
      Limits.comp_zero,sub_zero]
  have k : (X.cut c S ≫ P) ≫ z = z := by
    rw [Category.assoc,fix]
    exact (q.cube.laws.toLaws.cut_arr_assoc _ (hs.mono gc.sub) f).trans
      (congrArg (_ ≫ ·) cut)
  rw [← k]
  refine (rk_comp_le_left ..).trans (le_of_eq ?_)
  refine (q.larger.rk_reset_compl gc t ok apart (fun _ => out _) cv hs
    (fun _ => Set.subset_univ _)).trans ?_
  exact congrArg (_ * ·) (prod_congr rfl fun i _ =>
    congrArg (fun w : Window => w.mass / β - 1) (wide i).symm)

end Aquifer

/-! ### One-leaf commutation, with all cuts in retained variables -/

abbrev χ (X : Pond r.domain W C) (a : Test r) (s : Set (ℝ → ℝ)) : End (X.obj a) :=
  X.cut a s

abbrev button {a : Test r} {t : Ticket (Spring β)} (ok : t.Ok Spring.w a) : End (X.obj a) :=
  Ticket.reset q.pond ok

structure Keeps (H : Harvest a j) (i : J) (z : End (X.obj a)) : Prop where
  cut {S} (hs : IsSector H.base.face S) : Commute (χ X a S) z
  reset {t : Ticket (Spring β)} (ok : t.Ok Spring.w a) (eq : t.j = j i) (att : t.i ∈ H.base.face) :
    Commute (button q ok) z

def Fluff (H : Harvest a j) (i : J) (u : End (X.obj a)) : Prop :=
  ∀ ⦃z⦄, Keeps q H i z → Commute u z

namespace Fluff

lemma cut {H : Harvest a j} {i : J} {S} (hs : IsSector H.base.face S) :
    Fluff q H i (χ X a S) :=
  fun _ g => g.cut hs

lemma reset {H : Harvest a j} {i : J} {t : Ticket (Spring β)}
    (ok : t.Ok Spring.w a) (eq : t.j = j i) (att : t.i ∈ H.base.face) :
    Fluff q H i (button q ok) :=
  fun _ g => g.reset ok eq att

lemma direct {H : Harvest a j} {i : J} (v : Spring β) (le : v.w ≤ a.wind (j i)) :
    Fluff q H i (q.reset _ v (H.leaf i) le) :=
  reset q (v.ok (H.leaf i) le) rfl H.base.root_mem

variable {q} {H : Harvest a j} {i k : J} {u w : End (X.obj a)}

lemma mul (h : Fluff q H i u) (g : Fluff q H i w) : Fluff q H i (u*w) :=
  fun _ e => (h e).mul_left (g e)

lemma sub (h : Fluff q H i u) (g : Fluff q H i w) : Fluff q H i (u-w) :=
  fun _ e => (h e).sub_left (g e)

lemma zero : Fluff q H i 0 := fun _ _ => .zero_left _

lemma comm_cut (h : Fluff q H i u) {S} (hs : IsSector H.base.face S) :
    Commute u (χ X a S) :=
  h ⟨fun g => q.cube.laws.toLaws.cut_comm (hs.mono H.sprout.sub) (g.mono H.sprout.sub),
    fun ok eq _ => (Ticket.reset_cut q.laws ok
      (hs.mono (H.sprout.erase ok.leaf (eq ▸ H.outside i)).sub)).symm⟩

lemma comm (h : Fluff q H i u) (g : Fluff q H k w) (ne : i ≠ k) :
    Commute u w :=
  h ⟨fun hs => (g.comm_cut hs).symm,
    fun ok eq att => (g ⟨fun hs => Ticket.reset_cut q.laws ok
      (hs.mono (H.sprout.erase ok.leaf (eq ▸ H.outside i)).sub),
      fun ok' eq' att' => Ticket.reset_comm q.laws ok ok'
        ⟨eq ▸ eq' ▸ H.inj.ne ne,ne_of_mem_of_not_mem att (eq' ▸ H.outside k),
          ne_of_mem_of_not_mem att' (eq ▸ H.outside i)⟩⟩).symm⟩

end Fluff

omit [RankCat C] in
lemma χ_iInter [Fintype J] {S : J → Set (ℝ → ℝ)} (hs : ∀ i, IsSector a.face (S i))
    (l : X.Laws) :
    χ X a (⋂ i, S i) = nprod univ (fun i => χ X a (S i)) := by
  classical
  suffices ∀ s : Finset J, χ X a (⋂ i ∈ s, S i) = nprod s (fun i => χ X a (S i)) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact l.cut_univ _
  | insert i s hi ih =>
    have c : NComm (fun i => χ X a (S i)) := fun _ _ _ => l.toLaws.cut_comm (hs _) (hs _)
    rw [nprod_insert c hi,set_biInter_insert,←ih,Set.inter_comm]
    exact l.cut_inter (.biInter fun _ _ => hs _) (hs i)

/-! ### Piece on one cell -/

structure Quill (β : ℝ) (H : Harvest a j) (i : J) where
  cell : Set (ℝ → ℝ)
  sector : IsSector H.base.face cell
  v : Spring β
  le : v.w ≤ a.wind (j i)
  t : Ticket (Spring β)
  target : t.j = j i
  att : t.i ∈ H.base.face
  gate : cell ⊆ t.region r
  small : t.Ok Spring.w (a.small (j i) v.w le)

namespace Quill
variable {H : Harvest a j} {i : J} (e : Quill β H i)

lemma works (f : a.Restrict b) (le : e.v.w ≤ b.wind (j i)) :
    e.t.Ok Spring.w b :=
  e.small.change (e.target ▸ f.leaf (H.leaf i)) (f.sub e.small.attach) (by
    rw [e.target,Test.small_wind]; exact le) (fun ne =>
      (f.wind (Test.leaf_iff.mpr ⟨e.small.attach,ne⟩)).trans
        (a.small_ne (e.target ▸ e.small.ne) ..).ge)

lemma ok : e.t.Ok Spring.w a := e.works (.refl _) e.le

private def restrict (f : a.Restrict b) (le : e.v.w ≤ b.wind (j i))
    (H' : Harvest b j) (sub : H.base.face ⊆ H'.base.face) : Quill β H' i :=
  ⟨_,e.sector.mono sub,e.v,le,e.t,e.target,sub e.att,e.gate,
    e.works (f.trans (b.small_shrink ..).toRestrict) (Test.small_wind ..).ge⟩

abbrev p : End (X.obj a) := q.reset _ _ (H.leaf i) e.le
abbrev child : End (X.obj a) := button q e.ok

def piece (m : ℕ) : End (X.obj a) :=
  (if m = 0 then e.p q else e.child q - e.p q) * χ X a e.cell

lemma fluff (m) : Fluff q H i (e.piece q m) := by
  have p := Fluff.direct (H:=H) q e.v e.le
  refine Fluff.mul ?_ (.cut _ e.sector)
  split
  · exact p
  · exact (Fluff.reset q e.ok e.target e.att).sub p

lemma pre_cell (m) : e.piece q m * χ X a e.cell = e.piece q m := by
  rw [piece,mul_assoc, show _ * χ X a e.cell = _ from
    q.cube.laws.toLaws.cut_idem (e.sector.mono H.sprout.sub)]

lemma parent : (e.v.atRoot r (j i)).Ok Spring.w a := e.v.ok (H.leaf i) e.le

lemma square : e.p q * e.p q = e.p q :=
  Ticket.reset_idem q.laws e.parent

lemma post (m) : e.p q * e.piece q m = e.piece q m := by
  have pc : e.p q * e.child q = e.child q :=
    (Ticket.reset_same q.laws e.ok e.parent e.target).trans
      ((congrArg (_ ≫ ·) (q.laws.cut_univ a)).trans (Category.comp_id _))
  rw [piece,←mul_assoc]
  split
  · rw [square]
  · rw [mul_sub,square,pc]

lemma pre (m) : e.piece q m * e.p q = if m = 0 then e.piece q m else 0 := by
  have cp : e.child q * e.p q = χ X a (e.t.region r) * e.p q :=
    Ticket.reset_same q.laws e.parent e.ok e.target.symm
  have com := (Fluff.direct (H:=H) q e.v e.le).comm_cut e.sector
  change e.p q * _ = _ * e.p q at com
  have ge : χ X a (e.t.region r) * χ X a e.cell = χ X a e.cell :=
    (q.cube.laws.toLaws.proj a).comp_of_subset (e.sector.mono H.sprout.sub)
      e.ok.sector e.gate
  rw [piece,mul_assoc,←com,←mul_assoc]
  split
  · rw [square]
  · rw [sub_mul,square,cp,sub_mul,mul_assoc,com,←mul_assoc,ge,sub_self]

omit [RankCat C] in
private lemma sub_arr {A B : C} {u p : End A} {v r : End B} {f : A ⟶ B}
    (h : u ≫ f = f ≫ v) (k : p ≫ f = f ≫ r) :
    (u - p) ≫ f = f ≫ (v - r) :=
  (Preadditive.sub_comp ..).trans ((congrArg₂ (· - ·) h k).trans (Preadditive.comp_sub ..).symm)

private lemma piece_arr (f : a.Restrict b) (le : e.v.w ≤ b.wind (j i))
    (H' : Harvest b j) (sub : H.base.face ⊆ H'.base.face) (m) :
    e.piece q m ≫ X.arr f.le = X.arr f.le ≫ (e.restrict f le H' sub).piece q m := by
  let k := e.restrict f le H' sub
  have cut : χ X a e.cell ≫ X.arr f.le = X.arr f.le ≫ χ X b k.cell :=
    q.cube.laws.toLaws.cut_arr f.le (e.sector.mono H.sprout.sub)
  have p : e.p q ≫ X.arr f.le = X.arr f.le ≫ k.p q :=
    Ticket.reset_arr q.laws e.parent k.parent f
  rw [piece,piece,End.mul_def,End.mul_def,Category.assoc,←Category.assoc (X.arr f.le),
    ←cut,Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  split
  · exact p
  · exact sub_arr (Ticket.reset_arr q.laws e.ok k.ok f) p

variable (z : ∀ i, Quill β H i) (d : J → ℕ)

lemma comm : NComm (fun i => (z i).piece q (d i)) :=
  fun _ _ ne => Fluff.comm ((z _).fluff ..) ((z _).fluff ..) ne

variable [Fintype J]

def flock : End (X.obj a) :=
  nprod univ (fun i => (z i).piece q (d i))

lemma flock_pre (i) :
    flock q z d * (z i).p q = if d i = 0 then flock q z d else 0 := by
  classical
  have cf := comm q z d
  rw [flock,←insert_erase (mem_univ i),nprod_insert cf (notMem_erase _ _),
    (Commute.nprod_right (fun _ hk => cf (mem_erase.mp hk).1.symm)).eq,mul_assoc,(z i).pre]
  split
  · rfl
  · rw [mul_zero]

lemma flock_cell :
    χ X a (⋂ i, (z i).cell) ≫ flock q z d = flock q z d := by
  rw [χ_iInter (fun i => (z i).sector.mono H.sprout.sub) q.cube.laws]
  exact nprod_post _ (fun i _ =>
    nprod_pre_one (comm q z d) (mem_univ i) ((z i).pre_cell q (d i)))

lemma flock_lands : ∃ f, f ≫ X.arr H.sprout.le = flock q z d :=
  q.lands (fun i => (z i).v) H (fun i => (z i).le) _ (fun i =>
    nprod_post_one (comm q z d) (mem_univ i) ((z i).post q (d i)))

theorem rank [RankAdd C] :
    rk (flock q z d) ≤ rk (X.cut H.base (⋂ i, (z i).cell)) *
      ∏ i : {i // d i ≠ 0}, ((z i).v.w.mass / β - 1) := by
  have s := H.shrink (fun i => (z i).le)
  have g := H.broad (fun i => (z i).le) (fun i => (z i).v.gap.le)
  let b := H.pick (fun i => (z i).le)
  have hb : Harvest b j := ⟨fun i => s.leaf (H.leaf i),H.inj⟩
  have wide i := (H.pick_wind (fun i => (z i).le) i).symm
  let y i := (z i).restrict s.toRestrict (wide i).le hb le_rfl
  have sq : flock q z d ≫ X.arr s.le = X.arr s.le ≫ flock q y d :=
    nprod_natural _ fun i _ => (z i).piece_arr ..
  obtain ⟨f,hf⟩ := flock_lands q z d
  have fac : (X.arr s.le ≫ flock q y d) ≫ q.cube.back g = f := by
    rw [← sq,← hf,Category.assoc,Category.assoc,
      q.cube.laws.toLaws.arr_arr_assoc,q.cube.arr_back g,Category.comp_id]
  rw [←hf,←fac]
  refine (rk_comp_le_left ..).trans ((rk_comp_le_left ..).trans ((rk_comp_le_right ..).trans ?_))
  exact q.rank_fixed hb g.toSprout H.outside H.cover _ wide (.iInter fun i => (z i).sector)
    d _ (flock_cell q y d) (flock_pre q y d)

end Quill
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
