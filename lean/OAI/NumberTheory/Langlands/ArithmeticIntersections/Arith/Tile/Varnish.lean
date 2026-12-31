module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile.Marks
import OAI.NumberTheory.Langlands.SingularEnvelope

/-!
# Packing linear colors and the tile criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile

open CategoryTheory CategoryTheory.Langlands

open Filter Place
open scoped Ac _root_.Topology
variable {R : Arith} {X Y Z W : R.Bundle} {v : R.Place} [v.Central]
variable [Coherent R] {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Joint packing at finitely many vectors. -/
def Joint (X : R.Bundle) (F : V → Score X.Cut) : Prop :=
  ∀ s : Set V, s.Finite → ∀ d : ℝ, 0 < d →
    Stock X (fun p => ∃ f : V →ₗ[ℝ] ℝ, ∀ z ∈ s, Mark (F z) 0 p (f z) d)

/-- Tile properties expected on a canvas. -/
structure Varnish (X : R.Bundle) (F : V → Score X.Cut) : Prop where
  joint : Joint X F
  l1 (z) : (F z).L1
  calib (v : R.Place) [v.Central] (z) : Calib (v.paint X (F z)) (F z)
  agree (v : R.Place) [v.Central] (e : v.Eval) (z z') :
    v.cellCall e X X (F z) (F z') (aid _) = Langlands.singCall (F z) (F z') (aid _)

def Basis (R : Arith) [Coherent R] : Prop :=
  ∀ X : R.Bundle, ∀ P : X.ClearAxis, Varnish X P.point

namespace Varnish

variable {F : V → Score X.Cut} {G : V → Score Y.Cut}

lemma comp {U : Type} [AddCommGroup U] [Module ℝ U] (h : Varnish X F) (ℓ : U →ₗ[ℝ] V) :
    Varnish X (fun x => F (ℓ x)) where
  joint _ hs _ hd := (h.joint _ (hs.image ℓ) _ hd).mono fun _ ⟨f,r⟩ =>
    ⟨f.comp ℓ,fun z hz => r (ℓ z) ⟨_,hz,rfl⟩⟩
  l1 _ := h.l1 _
  calib v _ _ := h.calib v _
  agree v _ e _ _ := h.agree v e ..

variable [LocalSingAPI R] [SingAPI R.G]

lemma zero : Varnish X (fun _ : V => 0) where
  joint _ _ _ hd := Stock.of_one ⟨0,fun _ _ => Mark.trivial hd.le⟩
  l1 _ := Score.bounded_zero.l2.l1
  calib _ _ _ := Calib.zero.choice
  agree v _ e _ _ := by
    rw [Calib.zero.call Calib.zero, Paint.call_flat, Place.singCall,
        v.singLaw_aid, Langlands.singCall, SingAPI.singLaw_aid]
    rfl

variable [SlopeTensor R]

lemma tensor (hx : Varnish X F) (hy : Varnish Y G) :
    Varnish (X.tensor Y) (fun z => (F z).tensor (G z)) where
  joint s hs d hd := by
    refine (hx.joint s hs _ (half_pos hd)).tensor (hy.joint s hs _ (half_pos hd)) ?_
    rintro p q ⟨f,a⟩ ⟨g,b⟩
    refine ⟨f + g,fun z hz => ?_⟩
    have k := (a z hz).tensor (b z hz)
    rw [tensor_zero,add_halves] at k
    exact k
  l1 _ := (hx.l1 _).tensor_Sb (hy.l1 _)
  calib v _ z := ((hx.calib v z).tensor (hy.calib v z)).choice
  agree v _ e z z' := by
    rw [((hx.calib v z).tensor (hy.calib v z)).call
      ((hx.calib v z').tensor (hy.calib v z'))]
    have h := (hx.calib v z).valid.product (hx.calib v z').valid
      (hy.calib v z).valid (hy.calib v z').valid e (f := aid _) (g := aid _)
      (SingAPI.singLaw_integrable (hx.l1 z) (hx.l1 z') (aid _))
      (SingAPI.singLaw_integrable (hy.l1 z) (hy.l1 z') (aid _))
      (hx.agree v e z z') (hy.agree v e z z')
    rw [← SingAPI.singLaw_tensor, tMap_aid] at h
    exact (congrArg _ (tMap_aid (v.atL X.inB) (v.atL Y.inB)).symm).trans h

end Varnish

variable [LocalSingAPI R] [SlopeTensor R]

lemma Basis.calib (h : Basis R) {F} (p : X.Paintable F) (v : R.Place) [v.Central] :
    Calib (v.paint X F) F := by
  induction p with
  | zero => exact Calib.zero.choice
  | axis P z => exact (h _ P).calib v z
  | tensor _ _ a b => exact (a.tensor b).choice

lemma Basis.varnish [SingAPI R.G] (h : Basis R) {F} (c : X.Canvas (V := V) F) :
    Varnish X F := by
  induction c with
  | zero => exact .zero
  | axis P ℓ => exact (h _ P).comp ℓ
  | tensor _ _ a b => exact a.tensor b

variable {F : V → Score X.Cut} {G : V → Score Y.Cut}

/-- Keep a block as input to stock backward tests by distinguishing
one vector z (the one for the backward readout). -/
def Tag (F : V → Score X.Cut) (s : Set V) (z : V) (d : ℝ) (p : Endo X) (a : ℝ) : Prop :=
  ∃ f : V →ₗ[ℝ] ℝ, f z = a ∧ ∀ x ∈ s, Mark (F x) 0 p (f x) d

omit [LocalSingAPI R] [SlopeTensor R] in
lemma Tag.mark {s z d p a} (h : Tag F s z d p a) (hz : z ∈ s) :
    Mark (F z) 0 p a d := by
  obtain ⟨_,rfl,k⟩ := h
  exact k _ hz

omit [LocalSingAPI R] [SlopeTensor R] in
lemma Varnish.stock (h : Varnish X F) {s : Set V} (hs : s.Finite) (z : V)
    {d : ℝ} (hd : 0 < d) :
    Stock X (fun p => ∃ a, Tag F s z d p a) :=
  (h.joint _ hs _ hd).mono fun _ ⟨f,h⟩ => ⟨_,f,rfl,h⟩

private lemma mix_nonneg {a b x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)
    (h : a*x+b*y = z) : x ≤ z ∨ y ≤ z := by
  rcases le_total x y with l|l
  · left; nlinarith [mul_le_mul_of_nonneg_left l hb, congrArg (· * x) e]
  · right; nlinarith [mul_le_mul_of_nonneg_left l ha, congrArg (· * y) e]

omit [SlopeTensor R] in
lemma Varnish.convex (hx : Varnish X F) (hy : Varnish Y G) (e : v.Eval) (f) :
    Convex ℝ {x : V × ℝ | v.cellCall e X Y (F x.1) (G x.1) f x.2 = 0} := by
  rintro ⟨x,t⟩ hx₀ ⟨y,u⟩ hy₀ a b ha hb h
  let z := a • x + b • y
  change v.cellCall _ _ _ (F z) (G z) _ (a*t+b*u) = 0
  have vx (w) := (hx.calib v w).valid
  have vy (w) := (hy.calib v w).valid
  have cx (w) := (hx.calib v w).colored
  have cy (w) := (hy.calib v w).colored
  refine call_closure (vx z) (vy z) ?_
  intro δ hδ
  let d := δ / 4
  have hd : 0 < d := by unfold d; positivity
  rw [show δ = 2*d+2*d by dsimp [d]; ring, ← add_assoc]
  let s : Set V := {x,y,z}
  have hs : s.Finite := by simp [s]
  have hz : z ∈ s := by simp [s]
  refine Tint.backward (vx z) (vy z) (hx.stock hs z hd) (hy.stock hs z hd) hd.le
    (fun _ _ hp => (hp.mark hz).tint (cx z)) (fun _ _ hq => (hq.mark hz).tint (cy z)) ?_
  rintro p _ ⟨m,rfl,hp⟩ q _ ⟨n,rfl,hq⟩
  let g := v.atL.map p ≫ₐ f ≫ₐ v.atL.map q
  let u' := a*t+b*u+2*d-m z+n z
  have k w r (hw : w ∈ s) (hw' : v.cellCall e X Y (F w) (G w) f r = 0)
      (le : r-m w+n w+2*d ≤ u') : v.singCall e g u' ≤ 0 :=
    ((Paint.capped e g).secants.antitone le).trans <|
      ((hp w hw).tint (cx w)).forward ((hq w hw).tint (cy w)) ⟨vx w,vy w,hw'.le⟩
  have avg : a*(t-m x+n x+2*d)+b*(u-m y+n y+2*d) = u' := by
    simp only [u',z,map_add,map_smul,smul_eq_mul]
    linarith only [congrArg (· * d) h]
  exact (mix_nonneg ha hb h avg).elim (k x t (by simp [s]) hx₀) (k y u (by simp [s]) hy₀)

lemma Basis.rules [SingAPI R.G] (h : Basis R) (v : R.Place) [v.Central] : v.CellRules where
  shape _ _ _ _ _ hF hG _ := (h.calib hF v).valid.shape (h.calib hG v).valid ..
  cont hF hG _ _ := (h.calib hF v).valid.continuous (h.calib hG v).valid ..
  flat _ _ _ _ := (Calib.zero.call Calib.zero ..).trans (Paint.call_flat ..)
  zero _ _ _ _ _ hF hG _ := (h.calib hF v).valid.zero (h.calib hG v).valid ..
  id _ _ _ hF _ := (h.calib hF v).valid.aid_call ..
  add _ _ _ _ _ hF hG _ _ _ := (h.calib hF v).valid.add (h.calib hG v).valid ..
  neg _ _ _ _ _ hF hG _ := (h.calib hF v).valid.neg (h.calib hG v).valid ..
  seq _ _ _ _ _ _ _ hF hG hH _ _ _ _ :=
    (h.calib hF v).valid.seq (h.calib hG v).valid (h.calib hH v).valid ..
  spectator _ _ _ _ _ _ _ hF hG hH _ _ := by
    have a := h.calib hF v
    have b := h.calib hG v
    have c := h.calib hH v
    rw [(a.tensor c).call (b.tensor c)]
    exact a.valid.spectator b.valid c.valid ..
  tensor e _ _ _ _ _ _ _ _ hF hG hH hK _ _ _ _ hf hg := by
    have a := h.calib hF v
    have b := h.calib hG v
    have c := h.calib hH v
    have d := h.calib hK v
    rw [(a.tensor c).call (b.tensor d)]
    exact a.valid.tensor_pos b.valid c.valid d.valid e hf hg
  dom e _ _ _ _ hF hG _ _ hp := (h.calib hF v).dom (h.calib hG v) e hp
  rendering e _ _ _ _ hF hG _ hp hb _ hc := (h.calib hF v).rendering (h.calib hG v) e hp hb hc
  agree e _ _ _ _ hF hG hX hY p _ := (h.calib hF v).agree (h.calib hG v) e hX hY p
  changeColor _ _ _ _ _ _ hF _ _ := (h.varnish hF).agree v ..
  convex _ _ _ _ _ _ _ _ hF hG _ := (h.varnish hF).convex (h.varnish hG) ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
