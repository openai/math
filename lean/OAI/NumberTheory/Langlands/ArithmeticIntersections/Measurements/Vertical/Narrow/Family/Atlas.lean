module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Sound

/-!
# Every internal bit at once
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family

open Assembly

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable (A : Family p N κ)

/-- Change the common alphabet. -/
def castTo {X : Type} [Finite X] (x : Sigma Ls → X) :
    Family p N (Ls := Ls) (fun n l => x ⟨n,l⟩) :=
  { A with }

variable {X : Type} [Finite X]

def World.castTo {A : Family p N κ} (w : A.World) (x : Sigma Ls → X) :
    (A.castTo x).World := ⟨w.k,w.good,w.safe⟩

def castBack (x : Sigma Ls → X) (w : (A.castTo x).World) :
    A.World := ⟨w.k,w.good,w.safe⟩

abbrev atlas : Data p N (Sigma Ls) :=
  { A.data with
    bit := Raw.bit Sigma.mk
    Holds := fun w x u =>
      w.Has fun n => {Offer.record x ((Sigma.mk n) ⁻¹' u)} }

/-- Include all finite recasts. -/
class Tickets : Prop where
  self : Sound A
  cast {X : Type} [Finite X] (x : Sigma Ls → X) : Sound (A.castTo x)

attribute [local instance] Tickets.self Tickets.cast

private abbrev yes : Set Prop := id

private abbrev usePair (u v : Set (Sigma Ls)) :=
  fun i => (i ∈ u, i ∈ v)

variable [Tickets A]

set_option backward.isDefEq.respectTransparency.types false in
instance law_atlas : Law A.atlas :=
  { (Sound.law (A := A)) with
    rename_bit := fun e u => Law.rename_bit (d := (A.castTo u).data) e yes
    holds_ext := fun {w v y u} => Law.holds_ext (d := (A.castTo u).data)
      (u := World.castTo w u) (v := World.castTo v u) (y := y) (e := yes)
    bit_empty := Law.bit_empty (d := A.data)
    bit_univ := Law.bit_univ (d := A.data)
    bit_compl := fun u => Law.bit_compl (d := (A.castTo u).data) yes
    bit_inter := fun u v => Law.bit_inter (d := (A.castTo (usePair u v)).data)
      (Prod.fst ⁻¹' yes) (Prod.snd ⁻¹' yes)
    holds_empty := fun {w} => Law.holds_empty (d := A.data) (w := w)
    holds_univ := fun {w} => Law.holds_univ (d := A.data) (w := w)
    holds_compl := fun {w _ u} => Law.holds_compl (d := (A.castTo u).data)
      (w := World.castTo w u) (e := yes)
    holds_inter := fun {w _ u v} => Law.holds_inter (d := (A.castTo (usePair u v)).data)
      (w := World.castTo w _) (e := Prod.fst ⁻¹' yes) (f := Prod.snd ⁻¹' yes)
    convex_holds := fun w a u => Law.convex_holds (d := (A.castTo u).data)
      (World.castTo w u) a yes
    bit_realize := fun {w _ u} h => by
      obtain ⟨v,hv⟩ := Law.bit_realize (d := (A.castTo u).data)
        (w := World.castTo w u) (e := yes) h
      exact ⟨A.castBack u v,hv⟩
    read_bit := fun {w _ u} => Law.read_bit (d := (A.castTo u).data)
      (w := World.castTo w u) (e := yes)
    conditional := fun {w _ u} => Law.conditional (d := (A.castTo u).data)
      (w := World.castTo w u) (e := yes)
    copy := fun {w _ u} h y k => Law.copy (d := (A.castTo u).data)
      (w := World.castTo w u) (e := yes) h y (fun b hb r hr =>
        let ⟨v,hv⟩ := k b hb r hr
        ⟨World.castTo v u,hv⟩) }

variable {A} (M : Model A.atlas) (g : Sigma Ls → X)

local notation "B" => A.castBack g

/-- Restrict the all-bits model to a fixed alphabet. -/
def restrict : Model (A.castTo g).data where
  A w := M.A (B w)
  bit w t u := M.bit (B w) t (g ⁻¹' u)
  cuts w := M.cuts (B w)
  rel := M.rel
  map {u v _} h := M.map (u := B u) (v := B v) h
  val w := M.val (B w)

open Model

theorem good_restrict [h : M.Good] : (restrict M g).Good where
  norm_one_le w := h.norm_one_le (B w)
  normOne {w} := h.normOne (w := B w)
  spectral {w} := h.spectral (w := B w)
  bit_empty {w₀} := h.bit_empty (w₀ := B w₀)
  bit_univ {w₀} := h.bit_univ (w₀ := B w₀)
  proj_smul {w₀} := h.proj_smul (w₀ := B w₀)
  norm_proj_le {w₀} := h.norm_proj_le (w₀ := B w₀)
  glue {w₀} := h.glue (w₀ := B w₀)
  half_iff {w₀} := h.half_iff (w₀ := B w₀)
  rel_scalar {w₀} := h.rel_scalar (w₀ := B w₀)
  rel_add {w₀} := h.rel_add (w₀ := B w₀)
  rel_mul {w₀} := h.rel_mul (w₀ := B w₀)
  rel_proj {w₀} := h.rel_proj (w₀ := B w₀)
  rel_symm {w₀} := h.rel_symm (w₀ := B w₀)
  secant {w₀} := h.secant (w₀ := B w₀)
  bit_compl {w₀ _ u} := h.bit_compl (w₀ := B w₀) (u := g ⁻¹' u)
  bit_inter {w₀ _ u v} := h.bit_inter (w₀ := B w₀) (u := g ⁻¹' u) (v := g ⁻¹' v)
  copy {w₀ _ _ _ u} := h.copy (w₀ := B w₀) (u := g ⁻¹' u)
  copied {w₀ _ _ _ u} := h.copied (w₀ := B w₀) (u := g ⁻¹' u)
  rel_bit {w₀ _ _ u} := h.rel_bit (w₀ := B w₀) (u := g ⁻¹' u)
  rename_rep {w v} := h.rename_rep (w := B w) (v := B v)
  map {w v} := h.map (w := B w) (v := B v)
  total {w} := h.total (w := B w)
  unique {w} := h.unique (w := B w)
  trans {w} := h.trans (w := B w)
  common {w} := h.common (w := B w)
  val_add {w} := h.val_add (w := B w)
  val_mul {w} := h.val_mul (w := B w)
  grade_val {w} := h.grade_val (w := B w)
  rel_val {w} := h.rel_val (w := B w)
  val_sc w := h.val_sc (B w)
  val_bit {w _ e} := h.val_bit (w := B w) (e := g ⁻¹' e)
  map_refl {u} := h.map_refl (u := B u)
  map_trans {u v w} := h.map_trans (u := B u) (v := B v) (w := B w)
  map_val {u v} := h.map_val (u := B u) (v := B v)
  map_cuts {u v} := h.map_cuts (u := B u) (v := B v)
  norm_map_le {u v} := h.norm_map_le (u := B u) (v := B v)
  norm_map_free {u v} := h.norm_map_free (u := B u) (v := B v)
  on_val {w} := h.on_val (w := B w)
  on_right {w} := h.on_right (w := B w)
  on_left {w} := h.on_left (w := B w)
  on_band {w} := h.on_band (w := B w)
  read_iff {w} := h.read_iff (w := B w)
  map_bit {u v} p {_ e} := h.map_bit (u := B u) (v := B v) p (e := g ⁻¹' e)
  represent {u _} x :=
    let ⟨v,k⟩ := h.represent (u := B u) x
    ⟨World.castTo v g,k⟩
  upgrade {u _} x _ _ c q _ z r _ f :=
    let ⟨v,k⟩ := h.upgrade (u := B u) x c q z r f
    ⟨World.castTo v g,k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family
