module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Drivers
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Reflect
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardBasic
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Primitive lens thread
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V] [Module Torsion.P V]


variable {i : α} {l : Lens V} [Measured C] {h} (hb : b.Valid h)

include hb

theorem column_ext (hl : l.Valid) {x y}
    (hx : b.line i l x) (hy : b.line i l y)
    (he : ∀ j, x (.inl j) = y (.inl j)) : x = y := by
  obtain ⟨p, hx⟩ := hx
  obtain ⟨q, hy⟩ := hy
  obtain ⟨a, ha, ea⟩ := hb.lineAt_mono i hl (show p ≤ p ⊔ q from le_sup_left) hx
  obtain ⟨c, hc, ec⟩ := hb.lineAt_mono i hl (show q ≤ p ⊔ q from le_sup_right) hy
  have eq : a = c := by
    apply sub_eq_zero.mp
    apply hb.detect i l hl
    · unfold Board.col
      exact (bipro.tuple_sub a c).symm ▸ (b.lane i l _).sub_mem ha hc
    · intro j
      exact sub_eq_zero.mpr (b.grid.incl_injective _ (by rw [ea, ec, he]))
  exact funext fun _ => by rw [← ea, ← ec, eq]

theorem onLine_ext (hl : l.Valid) {a a'}
    (ha : D.OnLine i l a) (ha' : D.OnLine i l a')
    (he : ∀ j, a (.inl j) = a' (.inl j)) : a = a' :=
  funext fun t => D.injective (Grid.Actor.ext fun x =>
    congrFun (column_ext hb hl (ha x) (ha' x) (by intro j; rw [he])) t)

theorem OnLine.usingLens (hl : l.Valid) {a} (ha : D.OnLine i l a)
    {l' : Lens V} (hl' : l'.Valid) (f : l'.Index → l.Index)
    (hf : ∀ x t, l.column x (f t) = l'.column x t) :
    D.OnLine i l' (a ∘ f) :=
  (reflects_page hb hl ha).hit hl' _ (fun t => mem_page (f t))
    (by intro _ _ _; simp only [hf]; exact mul_comm ..)

omit hb

abbrev Func := Torsion.P → K0

structure Thread (D : Desk b) (i : α) (v : V) (fee : ℝ) (s : Set D.Double) : Prop where
  filed : D.Filed i s
  shift (z) : z ∈ s → D.Shift (axial i (strip fee)) z.2
  fine (z) : z ∈ s → D.Fine (axial i (fee,0)) z.2
  generates {f} : f ∈ Torsion.unary 2 → ∃ r, (fun x => f (x v), r) ∈ s
  injects : ∃ f ∈ Torsion.unary 2, ∃ r, (fun x => f (x v), r) ∈ s ∧ D.Inj r

private def atLens (v : V) {n} (f : Fin n → Func) : Lens V :=
  ⟨v, false, n, f⟩

variable [TorsionLaws]

omit [AddCommGroup V] [Module Torsion.P V] in
private theorem lens_ok (v : V) {n} {f : Fin n → Func} (hf : ∀ k, f k ∈ Torsion.unary 2) :
    (atLens v f).Valid := by
  rintro ((_ | _) | k)
  · change Torsion.thetaFn ^ 2 ∈ Torsion.unary 2
    rw [pow_two, ← one_add_one_eq_two]
    exact Torsion.unary_mul Torsion.unary_theta Torsion.unary_theta
  · exact Torsion.unary_thetaX
  · exact hf k

private def canon (v : V) := atLens v (Fin.elim0 : Fin 0 → Func)

omit [AddCommGroup V] [Module Torsion.P V] in
private theorem canon_ok (v : V) : (canon v).Valid :=
  lens_ok _ (fun k => Fin.elim0 k)

variable [Fintype α] [IsOrderedAddMonoid P] {v : V}

private structure Tied (D : Desk b) (i : α) (v : V) (e : Bool → D.R)
    (fee : ℝ) {n} (f : Fin n → Func) (a : (atLens v f).Index → D.R) : Prop where
  shift (t) : D.Shift (axial i (strip fee)) (a t)
  line : D.OnLine i (atLens v f) a
  pair (j) : a (.inl j) = e j

include hb

private theorem tie (hv : 0 ≤ (canon v).cost h) {a}
    (ha : D.Opens (b.line i (canon v)) (axial i (strip ((canon v).cost h))) a)
    {n} {f : Fin n → Func} (hf : ∀ k, f k ∈ Torsion.unary 2) :
    ∃ a', D.Tied i v (a ∘ Sum.inl) ((canon v).cost h) f a' := by
  obtain ⟨c, hc, j, hj⟩ := D.exists_opens hb i (lens_ok v hf) hv
  let re : (canon v).Index → (atLens v f).Index := Sum.elim Sum.inl Fin.elim0
  have he x t : (atLens v f).column x (re t) = (canon v).column x t := by
    rcases t with ((_ | _) | k)
    · rfl
    · rfl
    · exact Fin.elim0 k
  have o := opens hb (canon_ok v) (fun t => hc.shift (re t))
    (OnLine.usingLens hb (lens_ok v hf) hc.hit (canon_ok v) re he) (.of_one (.inl j) hj)
  obtain ⟨z, hz, he⟩ := o.factor ha.shift ha.hit
  rw [sub_self] at hz
  refine ⟨(fun t => c t * z), ⟨fun t => ?_, fun x => ?_, fun j => he (.inl j)⟩⟩
  · simpa using! (hc.shift t).mul hz
  · simp only [map_mul, Grid.Actor.mul_apply]
    exact hc.hit _

omit [Fintype α] [IsOrderedAddMonoid P] in
private theorem tied_matches {n} {e fee} {f : Fin n → Func}
    (hf : ∀ k, f k ∈ Torsion.unary 2) {c}
    (hc : D.Tied i v e fee f c)
    (t) {g} (hg : g ∈ Torsion.unary 2) {a}
    (ha : D.Tied i v e fee (fun _ : Fin 1 => g) a)
    (ht : (atLens v f).theta t = g) :
    a (.inr (0 : Fin 1)) = c t := by
  let l := atLens v (fun _ : Fin 1 => g)
  let re : l.Index → (atLens v f).Index := Sum.elim Sum.inl (fun _ => t)
  have he x j : (atLens v f).column x (re j) = l.column x j := by
    rcases j with ((_ | _) | k)
    · rfl
    · rfl
    · exact congrFun ht (x v)
  have hl : l.Valid := lens_ok v fun _ => hg
  have eq : a = c ∘ re :=
    onLine_ext hb hl ha.line (hc.line.usingLens hb (lens_ok v hf) hl re he)
      (fun j => (ha.pair j).trans (hc.pair j).symm)
  exact congrFun eq (.inr (0 : Fin 1))

theorem thread (i) (hv : 0 ≤ h v) : ∃ s, D.Thread i v (2 * h v) s := by
  let fee := (canon v).cost h
  have eq : fee = 2 * h v := by
    change (↑(2 : ℚ) : ℝ) * h v = _
    rw [Rat.cast_ofNat]
  rw [← eq]
  have hn : 0 ≤ fee := by rw [eq]; exact mul_nonneg (by norm_num) hv
  obtain ⟨a, ha, j, hj⟩ := D.exists_opens hb i (canon_ok v) hn
  choose c hc using fun g : Torsion.unary 2 =>
    tie hb hn ha (f := fun _ : Fin 1 => g.val) (fun _ => g.property)
  let pair (g : Torsion.unary 2) : D.Double :=
    (fun x => g.val (x v), c g (.inr (0 : Fin 1)))
  refine ⟨Set.range pair, ?_, ?_, ?_, fun {g} hg => ⟨_, ⟨g, hg⟩, rfl⟩, ?_⟩
  · intro J _ z hz
    choose g hg using hz
    have := Fintype.ofFinite J
    let u := Fintype.equivFin J
    let f (k) := (g (u.symm k)).val
    have hf k : f k ∈ Torsion.unary 2 := (g _).property
    obtain ⟨c', hc'⟩ := tie hb hn ha hf
    refine ⟨atLens v f, c', lens_ok v hf, hc'.line, fun k => ?_⟩
    have he : (atLens v f).theta (.inr (u k)) = (g k).val :=
      show f _ = _ from by simp [f]
    rw [← hg k]
    dsimp only [pair]
    rw [tied_matches hb hf hc' _ (g k).property (hc _) he, ← he]
    exact mem_page (l := atLens v f) (.inr (u k))
  · rintro _ ⟨g, rfl⟩
    exact (hc g).shift _
  · rintro _ ⟨g, rfl⟩
    have he : axial i (fee, 0) = cover ∘ axial i (strip fee : P) := by
      funext k
      rcases eq_or_ne k i with rfl | hk
      · simp
      · simp [hk]
    rw [he]
    exact fine_of_line hb (lens_ok v (fun _ => g.property)) hn (hc g).shift (hc g).line _
  · let g : Torsion.unary 2 := ⟨_, canon_ok v (.inl j)⟩
    have hf : ∀ k : Fin 0, Fin.elim0 k ∈ Torsion.unary 2 := fun k => Fin.elim0 k
    have he := tied_matches hb hf ⟨ha.shift, ha.hit, (fun _ => rfl)⟩
      (.inl j) g.property (hc g) rfl
    exact ⟨g.val, g.property, _, ⟨g, rfl⟩, he.symm ▸ hj⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
