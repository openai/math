module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Opposite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.RankDual


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Rect

open _root_.CategoryTheory CategoryTheory Limits SharedCat Arc Filter Topology

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]

variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Flexible P]

private def loss {K : Type*} [Preorder K] {X Y : K ⥤ C} (f : X ⟶ Y) (k : K) : ℝ :=
  len (cokernel (f.app k))

section
variable {K : Type*} [Preorder K] {X Y : K ⥤ C} (f : X ⟶ Y) {i j k : K}

private lemma step (a : i ≤ j) (e : IsIso (Y.go a)) : loss f j ≤ loss f i := by
  rw [loss,loss,len_cokernel,len_cokernel, len_iso (asIso (Y.go a))]
  apply sub_le_sub_left
  calc rk (f.app i)
    _ = rk (f.app i ≫ Y.go a) := (rk_comp_mono ..).symm
    _ ≤ rk (f.app j) := by rw [← f.go_naturality]; exact rk_comp_le_right ..

private lemma loss_eq (a : i ≤ j) (e : IsIso (X.go a)) (e' : IsIso (Y.go a)) : loss f i = loss f j := by
  rw [loss,loss,len_cokernel,len_cokernel,len_iso (asIso (Y.go a)),
    ← rk_comp_mono _ (Y.go a), ← f.go_naturality, rk_epi_comp]

private lemma loss_add {a : i ≤ k} {b : j ≤ k}
    (hx : Duo (X.go a) (X.go b)) (hy : Duo (Y.go a) (Y.go b)) :
    loss f i + loss f j ≤ loss f k := by
  simp only [loss, len_cokernel, hy.length, ← add_sub_add_comm]
  apply sub_le_sub_left
  obtain ⟨p,q,h⟩ := hx
  nth_rw 1 [← Category.id_comp (f.app k), ← h.total, Preadditive.add_comp,
    Category.assoc, Category.assoc, f.go_naturality, f.go_naturality]
  refine (rk_add_le ..).trans (add_le_add ?_ ?_) <;>
    exact (rk_comp_le_right ..).trans (rk_comp_le_left ..)

end

section

variable {x y : ℝ} {X Y : Arc P ⥤ C} (f : X ⟶ Y)
variable (hx : Arced x X) (hy : Arced y Y)
include hx hy

private lemma amplify_slot (p : P) (n : ℕ) :
    ∃ q, ∃ a : p ≤ q, mass (q-p) = n * (mass p + y)⁻ ∧
      n * loss f (obs p) ≤ loss f (Arc.slot p q a) := by
  induction n with
  | zero =>
    exact ⟨p, le_rfl, by simp, by simpa only [loss,Nat.cast_zero,zero_mul] using len_nonneg _⟩
  | succ n ih =>
    obtain ⟨q,a,h,l⟩ := ih
    obtain ⟨r,g,e⟩ := fresh (sub_nonneg.mpr a) (negPart_nonneg (mass p + y))
    have t := g.tile_add
    refine ⟨_,t.ad,?_,?_⟩
    · rw [add_sub_right_comm, map_add,h,e,Nat.cast_succ,add_mul,one_mul]
    · rw [Nat.cast_succ,add_mul,one_mul]
      refine (add_le_add l ?_).trans (loss_add f (hx.duo t) (hy.duo t))
      exact step f _ (hy.crit_conn t.ac (by simpa))

private lemma amplify_line (p : P) (n : ℕ) :
    ∃ q : P, mass q + y = n * (mass p + y)⁻ ∧
      n * loss f (obs p) ≤ loss f (sec q) := by
  obtain ⟨q,a,h,l⟩ := amplify_slot f hx hy p n
  let R := Pad.repSlot (Classical.ofNonempty : Pad P) y a
  refine ⟨R.s, ?_, l.trans ?_⟩
  · rw [← h, ← R.fromSlot.diff, R.fromRep.diff, gain y, R.critical, sub_zero]
  · rw [loss_eq f _ (hx.excision R.fromSlot) (hy.excision R.fromSlot)]
    exact step f _ (hy.rep_iso R)

end

variable {I : Type*} {x y : I → ℝ} {X Y : Net (I → Arc P) C}
variable (f : X ⟶ Y) (hx : ArcLaw x X) (hy : ArcLaw y Y)
include hx hy

private lemma amplify (p : I → P) (n : ℕ) (s : Finset I) :
    ∃ z, (∀ i ∈ s, ∃ q, z i = sec q ∧ mass q + y i = n * (mass (p i) + y i)⁻) ∧
      (∀ i ∉ s, z i = obs (p i)) ∧
      (n:ℝ)^s.card * loss f (fun i => obs (p i)) ≤ loss f z := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun i => obs (p i), by simp⟩
  | @insert i s i_s ih =>
    obtain ⟨z,hz,gz,lz⟩ := ih
    obtain ⟨q,hq,lq⟩ := amplify_line (lineNat f i z) (hx i z) (hy i z) (p i) n
    change n * loss f (put i z (obs (p i))) ≤ loss f (put i z (sec q)) at lq
    rw [← gz _ i_s, show put i z (z i) = z from ?_] at lq
    · refine ⟨put i z (sec q), ?_, ?_, ?_⟩
      · intro j js
        rcases Finset.mem_insert.mp js with (rfl|js)
        · exact ⟨q, put_self .., hq⟩
        · have : j ≠ i := by aesop
          simpa [this] using hz j js
      · simp only [Finset.mem_insert,not_or]
        rintro j ⟨ji,js⟩; simpa [ji] using gz j js
      · rw [Finset.card_insert_of_notMem i_s, pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left lz (Nat.cast_nonneg _)).trans lq
    · funext j; by_cases ji : j = i <;> simp [ji]

omit hx hy

omit [IsOrderedAddMonoid P] [Flexible P] in
private lemma tendsto_volume [Fintype I] (q : ℕ → I → P)
    (d : I → ℝ) (hq : ∀ n i, mass (q n i) + y i = n * d i) (o : I → ℝ) :
    Tendsto (fun n => vol o (q n) / n ^ Fintype.card I) atTop (𝓝 (∏ i, (d i)⁺)) := by
  have h i : Tendsto (fun n : ℕ => (mass (q n i) + o i)⁺ / n) atTop (𝓝 (d i)⁺) := by
    have l : Tendsto (fun n : ℕ => d i + (o i - y i) / n) atTop (𝓝 (d i)) := by
      simpa using (tendsto_natCast_atTop_atTop.const_div_atTop (o i - y i)).const_add (d i)
    refine (l.max (tendsto_const_nhds (x := (0:ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by positivity
    change _ = (max _ 0) / _
    rw [← max_div_div_right hn'.le, zero_div]
    congr 1
    field_simp
    linarith [hq n i]
  simpa [vol,finprod_eq_prod_of_fintype, Finset.prod_div_distrib] using
    tendsto_finsetProd Finset.univ (fun i _ => h i)

variable [Finite I] {c : ℝ}
include hx hy

theorem epi_obs_of_mono_sec (vx : VolumeLaw x c (secsNet X))
    (vy : VolumeLaw y c (secsNet Y))
    (hm : ∀ B, Mono ((secsNat f).app B)) (p : I → P) :
    Epi (f.app (fun i => obs (p i))) := by
  cases nonempty_fintype I
  suffices loss f (fun i => obs (p i)) ≤ 0 by
    unfold loss at this
    have h := this.antisymm (len_nonneg _)
    rw [len_cokernel,sub_eq_zero] at h
    exact (rk_eq_len_target_iff _).mp h.symm
  let d (i) := (mass (p i) + y i)⁻
  have a (n : ℕ) : ∃ q : I → P, (∀ i, mass (q i) + y i = n * d i) ∧
      (n:ℕ)^Fintype.card I * loss f (fun i => obs (p i)) ≤
        c * vol y q - c * vol x q := by
    obtain ⟨z,h,-,l⟩ := amplify f hx hy p n Finset.univ
    choose q hq w using fun i => h i (Finset.mem_univ _)
    rw [funext hq, Finset.card_univ] at l
    refine ⟨q,w,?_⟩
    rw [← vx, ← vy]
    have := hm q
    rw [← rk_of_mono ((secsNat f).app q), ← len_cokernel]
    exact l
  choose q hq w using a
  have h o := (tendsto_volume q d hq o).const_mul c
  rw [← sub_self (c * ∏ i, (d i)⁺)]
  refine ge_of_tendsto ((h y).sub (h x)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  exact (le_div_iff₀' (by positivity)).mpr (w n)

/-- Monicity on sections, for equal volume multipliers, transfers to the dual. -/
theorem mono_dual_of_mono_sec (vx : VolumeLaw x c (secsNet X))
    (vy : VolumeLaw y c (secsNet Y))
    (hm : ∀ B, Mono ((secsNat f).app B)) (k : P) (p : I → P) :
    Mono ((secsNat (dualNat k f)).app p) := by
  have := epi_obs_of_mono_sec f hx hy vx vy hm (fun i => k - p i)
  exact inferInstanceAs (Mono (f.app (fun i => obs (k - p i))).op)

end BSD.P2.Rect

namespace BSD.P2.Rect

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C]

section

variable {I : Type*} {P : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
  {F G : Net (I → Arc P) C} (k : P)

theorem dualNat_bij : Function.Bijective (dualNat (F := F) (G := G) k) := by
  have rev : Function.Bijective (revAll (I := I) k) := (Function.Involutive.bijective (revAll_rev k))
  constructor
  · intro a b e
    ext x
    obtain ⟨x,rfl⟩ := rev.surjective x
    exact Quiver.Hom.op_inj (NatTrans.congr_app e x)
  · intro g
    have : ∃ f : ∀ x, F.obj x ⟶ G.obj x,
        ∀ y, f (revAll k y) = (g.app y).unop := by
      let e := Equiv.ofBijective _ rev
      exact (Equiv.piCongrLeft' (fun x => F.obj x ⟶ G.obj x) e.symm).surjective (fun y => (g.app y).unop) |>.imp
        fun _ h => congrFun h
    obtain ⟨f,hf⟩ := this
    refine ⟨⟨f,?_⟩,?_⟩
    swap
    · ext x
      exact hf x
    · intro x y
      obtain ⟨x,rfl⟩ := rev.surjective x
      obtain ⟨y,rfl⟩ := rev.surjective y
      intro h
      rw [hf,hf]
      have : y ≤ x := by simpa using revAll_anti k (leOfHom h)
      exact congrArg Quiver.Hom.unop (g.go_naturality this).symm

end

variable [Abelian C] [Length C] [Length.Complete C]
  {I : Type} [Finite I] {s : SeamTuple I Seam} {o p : I → ℝ} {c d : ℝ}

section

variable {W V W' V' : Net (I → Pole) C} {f : W ⟶ V} {f' : W' ⟶ V'}

omit [Finite I] in
theorem Through.restricts (h : Through f s) (k : ImageLaw f' s)
    (mono : ∀ B, Mono (f'.app B)) (b : V ⟶ V') :
    ∃! a : W ⟶ W', a ≫ f' = f ≫ b := by
  have fact (x) : ∃ a, a ≫ f'.app x = (f ≫ b).app x := by
    have l : imageSubobject ((f ≫ b).app x) ≤ imageSubobject (f'.app x) :=
      (h.post b x).trans (k x).ge
    rw [imageSubobject_mono (f'.app x), Subobject.image_le_iff] at l
    exact (Subobject.mk_factors_iff _ _).mp l
  choose a ha using fact
  have nat : ∀ {x y} (j : x ⟶ y), W.map j ≫ a y = a x ≫ W'.map j := by
    intro x y j
    rw [← cancel_mono (f'.app y), Category.assoc,ha,(f ≫ b).naturality,Category.assoc,f'.naturality,
      ← Category.assoc,ha]
  refine ⟨⟨a,@nat⟩,NatTrans.ext (funext ha), fun a' e => ?_⟩
  ext x
  rw [← cancel_mono (f'.app x)]
  exact (NatTrans.congr_app e x).trans (ha x).symm

/-- Rectangular morphisms restrict to shifts. -/
theorem Shift.restricts (h : Shift o c f s) (k : Shift p d f' s) (b : V ⟶ V') :
    ∃! a : W ⟶ W', a ≫ f' = f ≫ b :=
  h.through.restricts k.image k.mono b

end

section

variable {W V W' V' : Net (I → Arc Pole) C} {f : W ⟶ V} {f' : W' ⟶ V'}

theorem Shift.dual (h : Shift o c (secsNat f) s) (hw : ArcLaw (o - s.offset) W)
    (hv : ArcLaw o V) {k} (hk : mass k = 0) :
    Shift (-(o - s.offset)) c (secsNat (dualNat k f)) s where
  nonneg := h.nonneg
  target := hw.dual_measured h.volume hk
  volume := by
    rw [show -(o - s.offset) - s.offset = -o by abel]
    exact (hv.dual_measured h.target.volume hk).volume
  mono := mono_dual_of_mono_sec f hw hv h.volume h.target.volume h.mono k
  through := h.through.dual hw hv hk

private lemma extendsDual (h : Shift o c (secsNat f) s) (k : Shift p d (secsNat f') s)
    (hw : ArcLaw (o - s.offset) W) (hv : ArcLaw o V)
    (hw' : ArcLaw (p - s.offset) W') (hv' : ArcLaw p V')
    (a : W ⟶ W') :
    ∃! b : V ⟶ V', a ≫ f' = f ≫ b := by
  have z : mass (0 : Pole) = 0 := map_zero _
  have e := (k.dual hw' hv' z).restricts (h.dual hw hv z) (secsNat (dualNat 0 a))
  rw [((hv'.dual z).secsNat_bij (hv.dual z)).existsUnique_iff, (dualNat_bij _).existsUnique_iff] at e
  refine (existsUnique_congr (p := _) (q := fun b => a ≫ f' = f ≫ b) (fun b => ?_)).mp e
  rw [eq_comm, ← (dualNat_bij 0).injective.eq_iff,
    ← ((hv'.dual z).secsNat_bij (hw.dual z)).injective.eq_iff]
  rfl

end

/-- Conversely morphisms extend uniquely across effective shifts. -/
theorem Shift.extension {W V W' V' : Net (I → Pole) C} {f : W ⟶ V} {f' : W' ⟶ V'}
    (h : Shift o c f s) (k : Shift p d f' s) (a : W ⟶ W') :
    ∃! b : V ⟶ V', a ≫ f' = f ≫ b := by
  obtain ⟨wv, hw,-,rfl⟩ := h.source.box.exists_arced Classical.ofNonempty
  obtain ⟨vv, hv,-,rfl⟩ := h.target.box.exists_arced Classical.ofNonempty
  obtain ⟨wv', hw',-,rfl⟩ := k.source.box.exists_arced Classical.ofNonempty
  obtain ⟨vv', hv',-,rfl⟩ := k.target.box.exists_arced Classical.ofNonempty
  obtain ⟨f,rfl⟩ := (hw.secsNat_bij hv).surjective f
  obtain ⟨f',rfl⟩ := (hw'.secsNat_bij hv').surjective f'
  obtain ⟨a,rfl⟩ := (hw.secsNat_bij hw').surjective a
  rw [(hv.secsNat_bij hv').existsUnique_iff]
  refine (existsUnique_congr (fun b => ?_)).mp (extendsDual h k hw hv hw' hv' a)
  exact (hw.secsNat_bij hv').injective.eq_iff.symm

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
