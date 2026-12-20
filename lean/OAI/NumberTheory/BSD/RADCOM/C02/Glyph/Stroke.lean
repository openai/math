module
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Ore
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Icon
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsTensor

/-! # Reading literal blocks, and the ring laws -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph
open OAI.NumberTheory.HeckeWeil AR G
open Sheet Filter
open scoped Topology

namespace Stencil
open Glyph
open scoped Classical

variable {W : Coh} {F : NF} (S : Stencil W F)
variable {I J L : Slots} {n : ℕ}

variable [W.Strict]

/-- Realized component, on single inputs. -/
def Stamp (A : Bar n) (f : W.G.Arr) : Prop :=
  ∀ ⦃I : Slots⦄ ⦃c : Code F I n⦄ ⦃i j : I⦄ ⦃x⦄,
    Represents c i j A → c.src i = false → c.src j → S.Holds c x →
    (∀ k, k ≠ j → c.src k → x k = 0) → x i = f (x j)

lemma stamped (A : Bar n) :
    ∃ f, (f :ₒ S.X n ⟶ S.X n) ∧ (Ore F A → S.Stamp A f) := by
  by_cases h : Ore F A
  · obtain ⟨d,ds,dp⟩ := h.two
    obtain ⟨f,hf,fp⟩ := S.arrow_exists d ds
    refine ⟨f,hf,?_⟩
    intro _ I c i j x cp hi hj hx hz
    have ne : i ≠ j := by rintro rfl; simp [hi] at hj
    refine fp _ ((hx.thinner j hj hz).pair ne ?_)
    filter_upwards [cp,dp] with D a b z t
    have e : brick d D true false = brick c D i j := by
      ext r s : 1; exact (ι F).injective (congrFun (congrFun (b.trans a.symm) r) s)
    rw [solution_two ds, e]
    exact thin_entry t i ne
  · exact ⟨(S.X n).id, ⟨by simp, by simp⟩, fun a => (h a).elim⟩

def stroke (A : Bar n) : W.G.Arr := (S.stamped A).choose

lemma stroke_on (A : Bar n) : S.stroke A :ₒ S.X n ⟶ S.X n :=
  (S.stamped A).choose_spec.1

lemma stroke_stamp {A : Bar n} (a : Ore F A) : S.Stamp A (S.stroke A) :=
  (S.stamped A).choose_spec.2 a

variable {S} {c : Code F I n} {x : I → W.G.El}

/-- Thus the categorical solution also satisfies slot equations. -/
lemma Holds.row (hx : S.Holds c x) (i : I) (hi : c.src i = false)
    (A : I → Bar n) (a : ∀ j, Ore F (A j)) (p : ∀ j, c.src j → Represents c i j (A j)) :
    x i = ∑ j, if c.src j then S.stroke (A j) (x j) else 0 := by
  have this (j) : ∃ y, S.Holds c y ∧ (∀ k, c.src k → y k = if k = j then x k else 0) ∧
      y i = if c.src j then S.stroke (A j) (x j) else 0 := by
    cases hj : c.src j
    · refine ⟨_, Holds.zero, fun k hk => ?_, rfl⟩
      exact (ite_eq_right (by rintro rfl; simp [hj] at hk)).symm
    · obtain ⟨y,hy,e,z⟩ := S.solve_spike c j hj (hx.mem j)
      refine ⟨y,hy,fun k hk => ?_, ?_⟩
      · split
        · subst k; exact e
        · exact z k ‹_› hk
      · rw [ite_eq_left rfl, ← e]
        exact S.stroke_stamp (a j) (p j hj) hi hj hy z
  choose y hy e t using this
  have eq : x = fun k => ∑ j, y j k :=
    hx.unique (Holds.total hy) (fun k hk => by simp [fun j => e j k hk])
  rw [congrFun eq i]
  exact Finset.sum_congr rfl fun j _ => t j

lemma Holds.two {d : Code F .two n} {x : Bool → W.G.El} {A : Bar n} (hx : S.Holds d x)
    (hs : d.src = Bool.not) (a : Ore F A) (p : Represents d true false A) :
    x true = S.stroke A (x false) :=
  S.stroke_stamp a p (by simp [hs]) (by simp [hs]) hx (by
    intro k nk h; simp [hs,nk] at h)

variable (S) {A B C : Bar n}

lemma stroke_zero (n) : S.stroke (0 : Bar n) = (S.X n).zero (S.X n) := by
  refine (S.stroke_on _).ext ⟨by simp, by simp⟩ (fun x hx => ?_)
  obtain ⟨z,hz,e,_⟩ := S.solve_spike (axes F .two n Bool.not) false rfl hx
  rw [← e, ← hz.two rfl Ore.zero (represents_axes ..), hz.axes_elim true rfl]
  simp

lemma stroke_braid {m k} (h : n + m = k) :
    S.stroke (braid h) = (S.X n).swap (S.X m) := by
  obtain ⟨c,hc,p⟩ := braid_code F h
  have hs : (S.X n).swap (S.X m) :ₒ S.X k ⟶ S.X k := by
    subst k
    constructor
    · simp [S.X_join]
    · rw [Nat.add_comm]; simp [S.X_join]
  refine (S.stroke_on _).ext hs fun x hx => ?_
  have q : S.Holds c (fun b => if b then ((S.X n).swap (S.X m)) x else x) := by
    refine ⟨fun b => ?_, S.swap hc x hx⟩
    split
    · exact hs.tgt ▸ Arr.apply_mem _ x
    · exact hx
  exact (q.two hc.src (Ore.braid h) p).symm

lemma stroke_one (n) : S.stroke (1 : Bar n) = (S.X n).id := by
  rw [← braid_right n, S.stroke_braid, S.X_zero]
  simp

private abbrev tri := Slots.of (Fin 3)

private abbrev tip : Fin 3 → Bool := fun i => decide (i = 0)
private abbrev edge : Fin 3 → Bool := fun i => decide (i ≠ 2)

omit [W.Strict] in
private lemma triangle {u v : Code F tri n} (us : u.src = tip) (vs : v.src = edge)
    (left : Represents u 1 0 C) (out : Represents u 2 0 (A+B*C))
    (base : Represents v 2 0 A) (right : Represents v 2 1 B) :
    S.cut u ≤ S.cut v := by
  refine S.imply ?_
  filter_upwards [left,out,base,right] with D l o b r x hx
  have step (i) (hi : u.src i = false) :
      x i = (brick u D i 0).mulVec (x 0) := by
    rw [hx i hi, Fintype.sum_eq_single 0]
    intro k hk
    rw [brick_to (show u.src k = false by simpa [us,tip] using hk), Matrix.zero_mulVec]
  have eq : brick u D 2 0 = brick v D 2 0 + brick v D 2 1 * brick u D 1 0 := by
    apply Matrix.map_injective (ι F).injective
    beta_reduce
    rw [o, Matrix.map_add _ (map_add _), Matrix.map_mul, b,r,l]
    rfl
  intro i hi
  obtain rfl : i = 2 := by simpa [vs,edge] using hi
  rw [Fin.sum_univ_three, brick_to hi, Matrix.zero_mulVec, add_zero,
    step 1 (by rw [us]; rfl), step 2 (by rw [us]; rfl), eq,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]

private lemma affine_apply (a : Ore F A) (b : Ore F B) (c : Ore F C)
    {x} (hx : x ∈ (S.X n).full) :
    S.stroke (A+B*C) x = S.stroke A x + S.stroke B (S.stroke C x) := by
  have g := a.add (b.mul c)
  let path (i : Fin 3) := if i = 1 then C else A+B*C
  let dest (j : Fin 3) := if j = 0 then A else B
  have p i : Ore F (path i) := by unfold path; split <;> assumption
  have q j : Ore F (dest j) := by unfold dest; split <;> assumption
  obtain ⟨u,us,l⟩ := lift_bar (I := tri) tip (fun i _ => path i) (fun i _ => p i)
  obtain ⟨v,vs,r⟩ := lift_bar (I := tri) edge (fun _ j => dest j) (fun _ j => q j)
  have m : Represents u 1 0 C := l 1 0 rfl rfl
  have o : Represents u 2 0 (A+B*C) := l 2 0 rfl rfl
  have le := S.triangle us vs m o (r 2 0 rfl rfl) (r 2 1 rfl rfl)
  have ht : u.src 0 := by rw [us]; rfl
  obtain ⟨y,hy,e,z⟩ := S.solve_spike u 0 ht hx
  have hv : S.Holds v y := ⟨hy.mem, le hy.pack⟩
  have w := hv.row 2 (by rw [vs]; rfl) dest q (fun j hj => r 2 j rfl (vs ▸ hj))
  rw [Fin.sum_univ_three, vs] at w
  change y 2 = S.stroke A (y 0) + S.stroke B (y 1) + 0 at w
  rwa [add_zero, S.stroke_stamp g o (by rw [us]; rfl) ht hy z,
    S.stroke_stamp c m (by rw [us]; rfl) ht hy z, e] at w

lemma stroke_mul (a : Ore F A) (b : Ore F B) :
    S.stroke (A * B) = S.stroke A ⊚ S.stroke B := by
  refine (S.stroke_on _).ext ((S.stroke_on A).comp (S.stroke_on B)) fun x hx => ?_
  simpa [S.stroke_zero] using S.affine_apply Ore.zero a b hx

lemma stroke_add (a : Ore F A) (b : Ore F B) :
    S.stroke (A + B) = S.stroke A + S.stroke B := by
  refine (S.stroke_on _).ext ?_ fun x hx => ?_
  · simpa using S.stroke_on A
  rw [Arr.add_apply ((S.stroke_on A).par (S.stroke_on B))]
  simpa [S.stroke_one, Ob.id_apply hx] using S.affine_apply a b Ore.one hx

lemma stroke_sum {α : Type*} (s : Finset α) (A : α → Bar n) (a : ∀ i, Ore F (A i)) :
    S.stroke (∑ i ∈ s, A i) = (S.X n).sum (S.X n) s (fun i => S.stroke (A i)) := by
  induction s using Finset.induction with
  | empty => simp [S.stroke_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, S.stroke_add (a i) (Ore.sum s A a), ih,
      Ob.sum_insert hi (S.stroke_on _)]

/-! ## Right cylinder, then tensor -/

variable {m k : ℕ}

lemma stroke_cyl (h : n + m = k) (a : Ore F A) :
    S.stroke (kron h A 1) = S.stroke A * (S.X m).id := by
  obtain ⟨d,hs,p⟩ := a.two
  obtain ⟨u,cy,pu⟩ := p.cyl h
  let f (b : Slots.two) := if b then S.stroke A else (S.X n).id
  let s := S.cols n Slots.two
  have hf b : f b :ₒ S.X n ⟶ s.part b := by
    change f b :ₒ S.X n ⟶ S.X n
    unfold f
    split
    · exact S.stroke_on _
    · simp
  let g := s.lift (S.X n) f
  have im : g.im ≤ S.cut d := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Arr.mem_im.mp hy
    have hx' : x ∈ (S.X n).full := by simpa [g] using hx
    obtain ⟨z,hz,e,_⟩ := S.solve_spike d false (by simp [hs]) hx'
    have ez : z = fun b => f b x := by
      funext b
      cases b
      · exact e.trans (Ob.id_apply hx').symm
      · rw [hz.two hs a p, e]; rfl
    unfold g
    rw [s.lift_apply hf, ← ez]
    exact hz.pack
  let w := (S.X n).tensorJoinRight (S.X m) Slots.two ⊚ (g * (S.X m).id)
  have iw : w.im ≤ S.cut u := by
    rw [S.cyl cy]
    unfold w
    rw [Arr.im_comp, Arr.im_mul, Ob.im_id]
    exact Arr.map_mono _ (mul_le_mul' im le_rfl)
  have e : S.X k = S.X n * S.X m := by rw [← h, S.X_join]
  have pw b : (S.cols k Slots.two).pr b ⊚ w = f b * (S.X m).id := by
    unfold w cols
    rw [e, ← Arr.comp_assoc, Ob.pr_tensorJoinRight, ← Arr.comp_mul_comp,
      Arr.id_comp]
    · rw [← s.pr_lift hf]
    · simp
    · simp [g,s,cols]
    · simp
  refine (S.stroke_on _).ext ?_ fun x hx => ?_
  · rw [e]
    exact (S.stroke_on _).mul (by simp)
  have y := (S.holds_of_cut (iw (w.apply_mem_im x))).two (cy.src.trans hs)
    (Ore.kron h a Ore.one) pu
  rw [← Arr.comp_apply, pw, ← Arr.comp_apply (g := (S.cols k Slots.two).pr false), pw,
    show f false = (S.X n).id by rfl, ← Ob.id_mul, ← e, Ob.id_apply hx] at y
  exact y.symm

lemma stroke_kron (h : n + m = k) {B : Bar m} (a : Ore F A) (b : Ore F B) :
    S.stroke (kron h A B) = S.stroke A * S.stroke B := by
  have h' : m + n = k := by omega
  have left : S.stroke (kron h 1 B) = (S.X n).id * S.stroke B := by
    apply (Ob.mono_swap (S.X n) (S.X m)).cancel
    · rw [(S.stroke_on _).tgt, ← h, S.X_join, Ob.src_swap]
    · simp [(S.stroke_on B).tgt]
    have e := congrArg S.stroke (braid_kron h h' 1 B)
    rw [S.stroke_mul (Ore.braid _) (Ore.kron _ Ore.one b),
      S.stroke_mul (Ore.kron _ b Ore.one) (Ore.braid _), S.stroke_braid,
      S.stroke_cyl _ b] at e
    exact e.trans (Ob.swap_nat_on (by simp) (S.stroke_on B)).symm
  have t := kron_mul h A 1 1 B
  rw [mul_one, one_mul] at t
  rw [← t, S.stroke_mul (Ore.kron _ a Ore.one) (Ore.kron _ Ore.one b),
    S.stroke_cyl _ a, left, ← Arr.comp_mul_comp, Arr.comp_id, Arr.id_comp] <;>
    simp [(S.stroke_on A).src, (S.stroke_on B).tgt]

end Stencil
end OAI.NumberTheory.BSD.RADCOM.Graph
