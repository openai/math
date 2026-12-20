module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.LongHold
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Exhibit

/-! Transport control, including spectators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02
open G.Web
open OAI.NumberTheory.HeckeWeil.Ent (Reg Gate Scale)
open scoped OAI.NumberTheory.HeckeWeil.Ent

namespace Attack

variable {F : Frame} {W : Web F}
  {s : Scale}

abbrev delta {A : F} (g : A ⟶ᵍ A) (x : W A) := dist x (g ▷ᵍ x)

theorem delta_conjugate {A B : F} {g : A ⟶ᵍ A} {h : B ⟶ᵍ B} {x : W A} {y : W B}
    (k : A ⟶ᵍ B) (h₁ : k ▷ᵍ x = y) (h₂ : g ≫ᵍ k = k ≫ᵍ h) :
    delta g x = delta h y := by
  unfold delta
  rw [← dist_act W k, ← act_seq, h₂, act_seq, h₁]

variable (r : Recode (Ent.frame s) F) {A B : Reg s} {X : F}

def prep (x : W (r A ▣ X)) (y : W (r B)) : W ((r B ▣ r A) ▣ X) :=
  (F.assoc _ _ _)⁻¹ᵍ ▷ᵍ (y ⊗ᵍ x)

def reverse (g : Gate (A ×ₑ B) (A ×ₑ B)) :
    r B ▣ r A ⟶ᵍ r B ▣ r A :=
  F.swap .. ≫ᵍ joint r g ≫ᵍ F.swap ..

def reversedDefect (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : W (r A ▣ X)) (y : W (r B)) :=
  delta (reverse r g ⊠ᵍ F.id X) (prep (A := A) (B := B) r x y)

/-- Measure with spectator at right. -/
theorem swap_defect (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : W (X ▣ r A)) (y : W (r B)) :
    defect r g x y = reversedDefect r g (F.swap _ _ ▷ᵍ x) y := by
  apply delta_conjugate (g := extra r g)
    (F.swap _ _ ≫ᵍ F.id (r B) ⊠ᵍ F.swap .. ≫ᵍ (F.assoc ..)⁻¹ᵍ)
  · simp [prep]
  · apply F.faithful
    intro ω
    simp only [Frame.forall_pack]
    intro d a b
    obtain ⟨⟨a',b'⟩,e⟩ := F.pack.surjective (F.eval (joint r g) ω (F.pack (a,b)))
    simp [extra, reverse, ← e]

end Attack

namespace Attack

open Mark Layout

variable {F : Frame} {τ : Type} {W : Web (Mark.frame F τ)}
  {s : Scale} (r : Recode (Ent.frame s) F) {A B : Reg s} {L : Layout τ} {X : F}

abbrev toss (A X : F) (L : Layout τ) :
    (A ⌢ₘ empty) ▣ (X ⌢ₘ L) ⟶ᵍ ((A ▣ X) ⌢ₘ L) :=
  F.id _ ⌣ₘ Hom.left L

private theorem reverse_layout (g : Gate (A ×ₑ B) (A ×ₑ B)) :
    (reverse (Mark.lift (τ := τ) r) g).2 = .refl _ := by
  apply Hom.ext; rintro (_|_) <;> contradiction

theorem reversed_lift (g : Gate (A ×ₑ B) (A ×ₑ B))
    (x : W ((r A ▣ X) ⌢ₘ L)) (y : base W (r B)) :
    reversedDefect (W := W) (Mark.lift r) g ((toss (r A) X L)⁻¹ᵍ ▷ᵍ x) y =
    delta (((reverse r g ⊠ᵍ F.id X) ⌣ₘ .refl L))
      ((F.assoc (r B) (r A) X ⌣ₘ Hom.refl L)⁻¹ᵍ ▷ᵍ paste y x) := by
  unfold reversedDefect
  apply delta_conjugate
    ((Mark.frame F τ).assoc .. ≫ᵍ
     (Mark.frame F τ).id _ ⊠ᵍ toss (r A) X L ≫ᵍ
     toss (r B) _ L ≫ᵍ (F.assoc (r B) (r A) X ⌣ₘ Hom.refl L)⁻¹ᵍ)
  · simp [prep]
    rfl
  · apply Prod.ext
    · have e : (reverse (Mark.lift (τ := τ) r) g).1 = reverse r g := rfl
      simp [toss, Mark.gate, e]
    · simp only [Mark.seq_snd, Mark.par_snd, Mark.id_snd, reverse_layout]
      have er (M N : Layout τ) :
          (Hom.refl M).append (Hom.refl N) = .refl _ := by
        apply Hom.ext; rintro (_|_) <;> rfl
      rw [er]
      rfl

end Attack

namespace Exhibit

open Mark Exp Attack

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}
  {W : Web (Mark.frame F τ)} {V : Web (Exp.frame F D)}
  [Lat W] [Loose W] [Lat V] [BlockData V] (p : Exhibit W V)
  {s : Scale} (r : Recode (Ent.frame s) F) {A B : Reg s}
  {X : Exp.frame F D}

theorem see_assoc_inv (A B : F) (x : V (plain D A ▣ plain D B ▣ X)) :
    p.see (((Exp.frame F D).assoc ..)⁻¹ᵍ ▷ᵍ x) =
      (F.assoc A B X.phys ⌣ₘ .refl X.lay)⁻¹ᵍ ▷ᵍ p.see x := by
  let y := ((Exp.frame F D).assoc (plain D A) (plain D B) X)⁻¹ᵍ ▷ᵍ x
  change p.see y = _
  rw [← inv_act (F.assoc A B X.phys ⌣ₘ .refl X.lay) (p.see y), ← p.see_assoc]
  rw [show (Exp.frame F D).assoc (plain D A) (plain D B) X ▷ᵍ y = x from act_inv ..]

theorem reversed_eq (g : Gate (A ×ₑ B) (A ×ₑ B))
    (x : V (plain D (r A) ▣ X)) (y : base W (r B)) :
    reversedDefect (extend D r) g x (p.up y) =
      reversedDefect (W := W) (Mark.lift r) g
        ((toss (r A) X.phys X.lay)⁻¹ᵍ ▷ᵍ p.see x) y := by
  rw [reversed_lift]
  have e : reverse (extend D r) g = plainGate D (reverse r g) :=
    plain_ext _ _ rfl
  unfold reversedDefect delta prep
  rw [← p.dist_see, e, p.see_front, p.see_assoc_inv, p.see_ten]

def report (x : V (X ▣ plain D (r A))) :
    W ((X.phys ⌢ₘ X.lay) ▣ (Mark.lift r) A) :=
  ((Mark.frame F τ).swap _ _)⁻¹ᵍ ▷ᵍ
    ((toss (r A) X.phys X.lay)⁻¹ᵍ ▷ᵍ p.see ((Exp.frame F D).swap _ _ ▷ᵍ x))

theorem defect_eq (g : Gate (A ×ₑ B) (A ×ₑ B))
    (x : V (X ▣ plain D (r A))) (y : base W (r B)) :
    defect (extend D r) g x (p.up y) =
      defect (Mark.lift r) g (p.report r (A := A) x) y := by
  rw [swap_defect, swap_defect, reversed_eq, report, act_inv]

end Exhibit

section

variable {F : Frame} {s : Scale} {A B : Reg s}

/-- Measure control invariance after the zipped product. -/
theorem joint_fixed {W : Web F} (r : Recode (Ent.frame s) F)
    (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : W (r A ▣ r B)) :
    joint r g ▷ᵍ x = x ↔
      r.map g.up ▷ᵍ r.zip A B ▷ᵍ x = r.zip A B ▷ᵍ x := by
  rw [joint, act_seq, act_seq]
  constructor
  · intro h; exact (act_inv ..).symm.trans (congrArg (W.act (r.zip A B)) h)
  · intro h; rw [h, inv_act]

open Mark in
theorem zip_lift {τ : Type} {W : Web (Mark.frame F τ)} (r : Recode (Ent.frame s) F)
    (x : base W (r A)) (y : base W (r B)) :
    r.zip A B ▷ᵍ (x ⊗ᵍ y) = W.act ((Mark.lift r).zip A B)
      (W.ten (A := r A ⌢ₘ Layout.empty) (B := r B ⌢ₘ Layout.empty) x y) := by
  let e := includeBase F τ
  have eq : e.zip (r A) (r B) ≫ᵍ e.map (r.zip A B) = (Mark.lift r).zip A B :=
    Prod.ext (F.id_seq _) rfl
  rw [← eq, act_seq]
  rfl

end

open Mark Exp

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}
  {s : Scale}

namespace Promote

open AR.Rescale

variable {U : Web F} {V : Web (Exp.frame F D)} [Lat U] [Lat V]

section
variable [BlockData U] [BlockData V] (p : Promote U V) {A : F}

theorem up_anchor (t : ℝ) : p.up (anchor t : U A) = anchor t := by
  rw [anchor, p.up_shift, p.up_zero]; rfl

theorem size_up (x : U A) : size (p.up x) = size x := by
  rw [size, ← p.up_zero A, p.dist_up]; rfl

theorem center_up (x : U A) : Center (p.up x) ↔ Center x := by
  unfold Center; rw [← p.up_ten, p.size_up, p.size_up]

theorem up_mono {x y : U A} (h : x ≤ y) : p.up x ≤ p.up y := by
  rw [← inf_eq_left, ← p.up_inf, inf_eq_left.mpr h]

end

/-- Preservation after scaling. -/
@[instance_reducible] def scaled [Blocks U] [Blocks V] (p : Promote U V) (z : ℝ) :
    Promote (U.scaled z) (V.scaled z) where
  up x := rescale z (p.up x.val)
  dist_up x y := congrArg (factor z * ·) (p.dist_up x.val y.val)
  len_up x := congrArg (factor z * ·) (p.len_up x.val)
  up_inf x y := Rescale.ext (p.up_inf x.val y.val)
  up_sup x y := Rescale.ext (p.up_sup x.val y.val)
  up_zero A := Rescale.ext (p.up_zero A)
  up_shift x t := Rescale.ext (p.up_shift x.val (t / factor z))
  up_ten x y := Rescale.ext (p.up_ten x.val y.val)
  up_act g x := Rescale.ext (p.up_act g x.val)
  up_stack I x := Rescale.ext (p.up_stack I (fun i => (x i).val))
  up_mix I g x := Rescale.ext (p.up_mix I g x.val)

end Promote

namespace Exhibit

variable {W : Web (Mark.frame F τ)} {V : Web (Exp.frame F D)}
  [Lat W] [Loose W] [Lat V] [Blocks V] (p : Exhibit W V)
  (r : Recode (Ent.frame s) F)

theorem defect_scaled (z : ℝ) {A B : Reg s} (g : Gate (A ×ₑ B) (A ×ₑ B))
    {X : Exp.frame F D}
    (x : V.scaled z (X ▣ plain D (r A))) (y : (base W).scaled z (r B)) :
    defect (extend D r) g x ((p.toPromote.scaled z).up y) =
      defect (W := W.scaled z) (Mark.lift r) g (scalePt z (p.report r (A := A) x.val)) y :=
  congrArg (Rescale.factor z * ·) (p.defect_eq r g x.val y.val)

theorem anchors (z : ℝ) (ok : ℝ → Prop)
    (c : ∀ A, ℝ → (base W).scaled z (r A))
    (h : AnchorLaws (W := W.scaled z) (Mark.lift r) c ok) :
    AnchorLaws (extend D r) (fun A t => (p.toPromote.scaled z).up (c A t)) ok := by
  let f := p.toPromote.scaled z
  have zip (A B : Reg s) (x : (base W).scaled z (r A)) (y : (base W).scaled z (r B)) :
      (extend D r).zip A B ▷ᵍ (f.up x ⊗ᵍ f.up y) =
      f.up (A := r (A ×ₑ B))
        ((W.scaled z).act ((Mark.lift r).zip A B)
          ((W.scaled z).ten (A := (Mark.lift r) A) (B := (Mark.lift r) B) x y)) := by
    calc
      _ = f.up (r.zip A B ▷ᵍ (x ⊗ᵍ y)) := by rw [f.up_act, f.up_ten]
      _ = _ := congrArg (fun u : (base W).scaled z (r (A ×ₑ B)) => f.up u)
        (zip_lift (W := W.scaled z) (A := A) (B := B) r x y)
  change AnchorLaws (extend D r) (fun A t => f.up (c A t)) ok
  constructor
  · intro A
    exact (congrArg (fun u : (base W).scaled z (r A) => f.up u)
      (h.zero A)).trans (f.up_zero _)
  · intro A t u ht hu
    rw [f.dist_up]
    exact h.speed A ht hu
  · intro A t ht
    rw [f.center_up]
    exact (center_pull (W.scaled z) (Mark.includeBase F τ) (A := r A) _).mpr (h.center A ht)
  · intro A B g t ht
    change plainGate D (r.map g.up) ▷ᵍ _ = _
    rw [← f.up_act]
    exact congrArg (fun u : (base W).scaled z (r B) => f.up u) (h.act g ht)
  · intro A B t ht
    rw [zip]
    exact congrArg (fun u : (base W).scaled z (r (A ×ₑ B)) => f.up u) (h.ten A B ht)
  · intro A B g t u ht hu e
    have hc := h.control (A := A) (B := B) g ht hu e
    rw [joint_fixed] at hc ⊢
    rw [zip]
    change plainGate D (r.map _) ▷ᵍ _ = _
    rw [← f.up_act]
    exact congrArg (fun u : (base W).scaled z (r (A ×ₑ B)) => f.up u) hc
  · intro A B C X x g b t ht
    rw [p.defect_scaled, p.defect_scaled]
    exact h.ea _ g b ht

end Exhibit

variable {S : Signals F} {T : Signals (Exp.frame F D)} {σ : Type*}

namespace Expansion

variable {r : σ → Meter S τ} {r' : σ → Room T}
  (e : Expansion r r')

/-- After zooming. -/
abbrev zoom (z : σ → ℝ) :
    Gain (fun a => (r a).room.zoom (z a)) (fun a => (r' a).zoom (z a)) where
  p a := (e.exhibit a).toPromote.scaled _
  put := e.put
  cost := e.cost
  play a {_} x t := Rescale.ext (e.play a x (z a * t))

end Expansion

namespace Gain

variable {r : σ → Room S} {r' : σ → Room T}
  (e : Gain r r') (b : Buoy s S)

/-- Anchor names. -/
abbrev buoy : Buoy s T where
  r := extend D b.r
  anchor A := e.put (b.anchor A)
  free A := (e.cost _).trans_le (b.free A)

theorem buoy_at (a : σ) (A : Reg s) (t : ℝ) :
    (e.buoy b).atRoom (r' a) A t = (e.p a).up (b.atRoom (r a) A t) :=
  e.play _ _ _

end Gain

namespace Expansion

theorem hold_zoom {r : σ → Meter S τ} {r' : σ → Room T}
    (e : Expansion r r') (z : σ → ℝ) (b : Buoy s S) (a : σ)
    (h : LongHold b (r a) (z a)) :
    ((e.zoom z).buoy b).Holds ((r' a).zoom (z a)) := by
  unfold Buoy.Holds
  rw [funext fun A => funext fun t => (e.zoom z).buoy_at b a A t]
  exact (e.exhibit a).anchors b.r _ _ _ h

end Expansion

end OAI.NumberTheory.BSD.RADCOM.Enlarge
