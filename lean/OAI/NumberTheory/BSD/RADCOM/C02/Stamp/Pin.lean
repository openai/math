module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
public import OAI.NumberTheory.HeckeWeil.T.Basic.Score
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.HeckeWeil.T.Basic.Gen
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI

/-!
# Cheaper in every context

Calculus for `Gen.Cheaper`. Also tools for `Gen.pin`, via
`Gen.ask` on generators with Unit row.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type}

/-! ## Raw score with no row -/

def ask (P : Price Site C) (g : Gen K Unit) : WithBot ℝ :=
  P.score (g.view.map (cloud 1)) g.s (g.T ())

section
variable [ScoreAPI] [C.Full] (P : Price Site C)

lemma ask_eq_bot (g : Gen K Unit) :
    ask P g = ⊥ ↔ g.T = 0 := by
  rw [ask, P.score_eq_bot (g.sep.map _)]
  constructor
  · intro h
    ext ⟨⟩
    exact congrFun h _
  · intro h; rw [h]; rfl

lemma ask_congr {g h : Gen K Unit} {X : Type} (x : X → g.X) (y : X → h.X)
    (rel : ∀ p i j, g.view.rel p (x i) (x j) ↔ h.view.rel p (y i) (y j))
    (left : ∀ i, g.T () i ≠ 0 → i ∈ Set.range x)
    (right : ∀ i, h.T () i ≠ 0 → i ∈ Set.range y)
    (score : ∀ i, g.s (x i) = h.s (y i))
    (tensor : ∀ i, g.T () (x i) = h.T () (y i)) :
    ask P g = ask P h := by
  refine P.score_congr (g.sep.map _) (h.sep.map _) (g.hs.map _) (h.hs.map _) x y
    ?_ left right score tensor
  intro p i j
  exact forall_congr' fun a => forall_congr' fun _ => rel a i j

lemma ask_iso {g h : Gen K Unit} {e} (he : g.Iso h e) :
    ask P g = ask P h :=
  ask_congr P id e he.rel (fun i _ => ⟨i, rfl⟩) (fun i _ => e.surjective i) he.s (he.tensor ())

lemma ask_shift (g : Gen K Unit) (c : ℝ) :
    ask P (g.shift c) = ask P g + ↑c :=
  P.score_shift (g.sep.map _) (g.hs.map _) _ _

lemma ask_prod (g h : Gen K Unit) :
    ask P ((g.prod h).rows (fun _ => ((),()))) = ask P g + ask P h := by
  have H := P.score_tmul (g.sep.map (cloud 1)) (g.hs.map _) (h.sep.map (cloud 1))
    (h.hs.map _) (g.T ()) (h.T ())
  rw [← View.map_prod] at H
  exact H

lemma ask_translate (na : ¬ C.arch) (g : Gen K Unit) (e : Plane) :
    ask P (g.move (· + e)) = ask P g := by
  have h := P.score_transl na (g.sep.map (cloud 1)) (g.hs.map _) (g.T ()) (cloud 1 e)
  have eq : (· + cloud 1 e) ∘ cloud 1 = cloud 1 ∘ (· + e) := by
    funext x
    exact congrArg (WithLp.toLp 2) (Prod.ext (add_zero _) (smul_add (1 : ℝ) x e).symm)
  rw [View.map_map, eq, ← View.map_map] at h
  exact h

lemma ask_eq_hubPrice (g : Gen K Unit) (J : ℝ) :
    ask P g = P.hubPrice 1 g J := by
  refine P.score_congr (g.sep.map _)
    ((View.separates_atom ..).prod (g.sep.map _)) (g.hs.map _)
    ((g.hs.map _).comap Prod.snd (fun _ _ _ h => h.2))
    id (fun x => ((),x)) ?_ (fun i _ => ⟨i,rfl⟩) (fun i _ => ⟨i.2,rfl⟩)
    (fun _ => rfl) (fun _ => rfl)
  intro p i j
  exact ⟨fun h => ⟨fun _ => rfl, h⟩, fun h => h.2⟩

lemma Gets.ask_le [GetsAPI] {g h : Gen K Unit} {s : Finset Plane} {c : ℝ}
    (p : Gets C 1 s c g h) :
    ask P g ≤ ask P h + ↑c := by
  rw [ask_eq_hubPrice P _ 0, ask_eq_hubPrice P _ 0]
  exact p.hub P 0

end

/-! ## Pin via trace -/

@[instance_reducible] def traceProd (g h : Gen K R) : Gen K Unit :=
  { g.prod h with T := Matrix.of fun _ p => ∑ᶠ r, g.T r p.1 * h.T r p.2 }

section
variable [Finite R] (P : Price Site C)

lemma pin_eq (g h : Gen K R) :
    pin P g h = ask P (g.traceProd h) := rfl

variable [ScoreAPI] [C.Full]

lemma pin_iso {g h : Gen K R} {e} (he : g.Iso h e) (z : Gen K R) :
    pin P z g = pin P z h := by
  refine ask_iso P (g := z.traceProd g) (h := z.traceProd h)
    (e := (Equiv.refl z.X).prodCongr e) ⟨?_, ?_, ?_⟩
  · exact fun p i j => and_congr_right' (he.rel p i.2 j.2)
  · exact fun i => congrArg (z.s i.1 + ·) (he.s i.2)
  · intro r i
    exact finsum_congr (fun u => congrArg (z.T u i.1 * ·) (he.tensor u i.2))

lemma pin_comm (g h : Gen K R) : pin P g h = pin P h g := by
  rw [pin_eq, pin_eq]
  refine ask_iso P (e := Equiv.prodComm g.X h.X)
    ⟨fun _ _ _ => and_comm, fun i => add_comm (g.s i.1) (h.s i.2), fun _ i => ?_⟩
  exact finsum_congr (fun u => mul_comm (g.T u i.1) (h.T u i.2))

lemma pin_shift (z g : Gen K R) (c : ℝ) : pin P z (g.shift c) = pin P z g + ↑c := by
  rw [pin_eq, pin_eq, ← ask_shift]
  exact ask_iso P (e := Equiv.refl (z.X × g.X))
    ⟨fun _ _ _ => Iff.rfl, fun i => (add_assoc (z.s i.1) (g.s i.2) c).symm, fun _ _ => rfl⟩

lemma pin_translate (na : ¬ C.arch) (z g : Gen K R) (e : Plane) :
    pin P z (g.move (· + e)) = pin P (z.move (· - e)) g := by
  rw [pin_eq, pin_eq]
  refine Eq.trans ?_ (ask_translate P na _ e)
  refine ask_iso P (e := Equiv.refl (z.X × g.X))
    ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  have eq : z.view.prod (g.view.map (· + e)) =
      ((z.view.map (· - e)).prod g.view).map (· + e) := by
    rw [View.map_prod, View.map_map,
      show (· + e) ∘ (· - e) = id by funext x; exact sub_add_cancel .., View.map_id]
  intro p i j
  exact (congrArg (fun v => v.rel p i j) eq).to_iff

end

lemma traceProd_eq [Fintype R] (g h : Gen K R) :
    traceProd g h = (g.prod h).left
      (Matrix.of fun _ p => if p.1 = p.2 then 1 else 0) := by
  unfold traceProd left prod
  refine congrArg (fun T : Matrix Unit (g.X × h.X) K => {g.prod h with T}) ?_
  ext i p
  simp only [Matrix.mul_apply, Matrix.of_apply,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp

lemma pin_left [Fintype R] [Fintype A] (P : Price Site C)
    (z : Gen K A) (M : Matrix A R K) (g : Gen K R) :
    pin P z (g.left M) = pin P (z.left M.transpose) g := by
  dsimp only [pin, left]
  refine congrArg (P.score _ _) ?_
  funext i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, finsum_eq_sum_of_fintype,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, mul_comm (z.T _ _) (M _ _)]

/-- Pull back pinning against a product `g * h` to pinning against `g`. -/
@[instance_reducible] def curryRight (z : Gen K (R × A)) (h : Gen K A) : Gen K R :=
  { z.prod h with T := Matrix.of fun r p => ∑ᶠ a, z.T (r,a) p.1 * h.T a p.2 }

lemma pin_prod [Finite R] [Finite A] [ScoreAPI] [C.Full]
    (P : Price Site C) (z : Gen K (R × A)) (g : Gen K R) (h : Gen K A) :
    pin P z (g.prod h) = pin P (z.curryRight h) g := by
  rw [pin_eq, pin_eq]
  refine ask_iso P (e :=
    ((Equiv.refl z.X).prodCongr (Equiv.prodComm g.X h.X)).trans
      (Equiv.prodAssoc ..).symm) ⟨?_, ?_, ?_⟩
  · exact fun _ _ _ => (and_congr_right' and_comm).trans and_assoc.symm
  · exact fun i => (congrArg (z.s i.1 + ·) (add_comm (g.s i.2.1) (h.s i.2.2))).trans
      (add_assoc ..).symm
  · let := Fintype.ofFinite R
    let := Fintype.ofFinite A
    rintro _ ⟨x,y,w⟩
    change (∑ᶠ p : R × A, z.T p x * (g.T p.1 y * h.T p.2 w)) =
      ∑ᶠ r, (∑ᶠ a, z.T (r,a) x * h.T a w) * g.T r y
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul,
      mul_comm (g.T _ _) (h.T _ _), mul_assoc]

/-! ## Cheaper -/

section
variable [Finite R] {g h k : Gen K R} {b c : ℝ}

lemma Gets.cheaper [ScoreAPI] [GetsAPI] [C.Full]
    {s : Finset Plane} (p : Gets C 1 s c g h) : Cheaper C g h c := by
  intro P z
  let := Fintype.ofFinite R
  let t := s ∪ z.finite_supp.toFinset
  have hz : z.In t := fun x hx => .inr (Finset.mem_union.mpr (.inr
    ((Set.Finite.mem_toFinset _).mpr hx)))
  have q := (Gets.refl hz).prod (p.weaken (Finset.subset_union_left (s₂ := _)))
  rw [zero_add] at q
  rw [pin_eq, pin_eq, traceProd_eq, traceProd_eq]
  exact (q.left _).ask_le P

lemma Cheaper.refl (g : Gen K R) : Cheaper C g g 0 := by intro P z; simp

lemma Cheaper.trans (p : Cheaper C g h b) (q : Cheaper C h k c) :
    Cheaper C g k (b+c) := by
  intro P z
  rw [add_comm b c, WithBot.coe_add, ← add_assoc]
  exact (p P z).trans (add_le_add_left (q P z) _)

lemma Cheaper.mono (p : Cheaper C g h b) (le : b ≤ c) : Cheaper C g h c :=
  fun P z => (p P z).trans (add_le_add_right (WithBot.coe_le_coe.mpr le) _)

end

lemma rows_eq_left [Fintype R] (g : Gen K R) (f : A → R) :
    g.rows f = g.left (Matrix.of fun a r => if f a = r then 1 else 0) := by
  unfold rows left
  refine congrArg (fun T : Matrix A g.X K => {g with T}) ?_
  ext
  simp [Matrix.mul_apply]

lemma Cheaper.left [Fintype R] [Finite A]
    {g h : Gen K R} {c : ℝ} (p : Cheaper C g h c) (M : Matrix A R K) :
    Cheaper C (g.left M) (h.left M) c := by
  let := Fintype.ofFinite A
  intro P z; rw [pin_left, pin_left]; exact p P _

lemma prod_swap (g : Gen K R) (h : Gen K A) :
    Iso (g.prod h) ((h.prod g).rows Prod.swap) (Equiv.prodComm ..) :=
  ⟨fun _ _ _ => and_comm, fun i => add_comm (g.s i.1) (h.s i.2),
    fun r i => mul_comm (g.T r.1 i.1) (h.T r.2 i.2)⟩

section
variable [Finite R] [Finite A] {g h : Gen K R} {b c : ℝ}

lemma Cheaper.rows (p : Cheaper C g h c) (f : A → R) :
    Cheaper C (g.rows f) (h.rows f) c := by
  let := Fintype.ofFinite R
  rw [rows_eq_left, rows_eq_left]
  exact p.left _

variable [ScoreAPI] [C.Full]

lemma Iso.cheaper {e} (he : g.Iso h e) : Cheaper C g h 0 := by
  intro P z; simp [pin_iso P he]

lemma Cheaper.prod_right (p : Cheaper C g h c) (a : Gen K A) :
    Cheaper C (g.prod a) (h.prod a) c := by
  intro P z; rw [pin_prod, pin_prod]; exact p P _

lemma Cheaper.prod_left (p : Cheaper C g h c) (a : Gen K A) :
    Cheaper C (a.prod g) (a.prod h) c := by
  intro P z; rw [pin_iso P (prod_swap a g), pin_iso P (prod_swap a h)]
  exact (p.prod_right a).rows _ P z

lemma Cheaper.prod (p : Cheaper C g h b)
    {g' h' : Gen K A} (q : Cheaper C g' h' c) :
    Cheaper C (g.prod g') (h.prod h') (b+c) :=
  (p.prod_right g').trans (q.prod_left h)

lemma Cheaper.translate (p : Cheaper C g h c) (na : ¬ C.arch) (e : Plane) :
    Cheaper C (g.move (· + e)) (h.move (· + e)) c := by
  intro P z
  rw [pin_translate P na, pin_translate P na]
  exact p P _

lemma Cheaper.shift (p : Cheaper C g h c) (a b : ℝ) :
    Cheaper C (g.shift a) (h.shift b) (c + a - b) := by
  intro P z
  rw [pin_shift, pin_shift, add_assoc, ← WithBot.coe_add, add_sub_cancel,
    WithBot.coe_add, ← add_assoc]
  exact add_le_add_left (p P z) _

end

lemma contract_eq_left [Fintype R] [Fintype A] (dir : Plane) (J : ℝ)
    (x : Gen K R) (y : Gen K (R × A)) :
    contract dir J x y = ((x.move (· - J • dir)).prod y).left
      (Matrix.of fun a p => if (p.1,a) = p.2 then 1 else 0) := by
  unfold contract left prod move
  refine congrArg
    (fun T : Matrix A (x.X × y.X) K => { (x.move (· - J • dir)).prod y with T }) ?_
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp

lemma Cheaper.contract [ScoreAPI] [C.Full] [Fintype R] [Finite A]
    {x x' : Gen K R} {y y' : Gen K (R × A)} {b c : ℝ}
    (p : Cheaper C x x' b) (q : Cheaper C y y' c)
    (na : ¬ C.arch) (dir : Plane) (J : ℝ) :
    Cheaper C (contract dir J x y) (contract dir J x' y') (b+c) := by
  let := Fintype.ofFinite A
  rw [contract_eq_left, contract_eq_left]
  simp only [sub_eq_add_neg]
  exact ((p.translate na _).prod q).left _

end OAI.NumberTheory.HeckeWeil.T.Gen
