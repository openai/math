module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Tiles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Gauss
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Split

/-!
# Tiling puts the parcel into the combined jet tests

Under `Pays`, transfer either into a hard jet dial (weight cutoff) or
into a jet+pin dial (discounted control at one archimedean cell).
Group terms by finite tiles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open Edge

variable {μ : Type} [Fintype μ] {u : Ultrafilter ℕ} {F : GField}
  {p : Base μ} {t : Tw μ} {m : Pin} {a : μ → ℝ}
  {S : Spot μ} {c ε : ℝ} {d : Dial μ}

lemma enter (h : Tiled S u F t c) (D : Dial μ) (s : ℝ)
    (hc : ∀ {ε}, 0 < ε → ∀ {l g}, TileRun S u F t c ε l g →
      ∀ y ∈ bare u p F, (↑g : Raw μ u)*y ∈ D.lit u F m a (s-ε)) :
    parcel u p t F ≤ D.lit u F m a s := by
  rw [Dial.lit_left]
  refine le_iInf₂ fun r hr => ?_
  have he := sub_pos.mpr hr
  obtain ⟨J,g,hg,ht⟩ := h (s-r) he
  have eq : twist u t = ∑ j, (↑(g j) : Raw μ u) := by
    rw [← coe_sum_raw]
    exact (Germ.coe_eq.mpr hg).symm
  rintro _ ⟨y,hy,rfl⟩
  change twist u t * y ∈ _
  rw [eq,Finset.sum_mul]
  exact sum_mem (fun j _ => by simpa using hc he (ht j) y hy)

namespace TileRun

variable {l : μ → ℝ} {g : ℕ → Poly μ} {y : Raw μ u}

lemma dial (h : TileRun S u F t c ε l g) (hf : Fit m a p t)
    (hd : Weighs S.x S.w d) (hy : y ∈ bare u p F) :
    (↑g : Raw μ u) * y ∈ d.lit u F m a (dot S.w l) := by
  apply hd.forward
  · rw [← bare_root]
    apply (bare_mono hf)
    exact ride (h.eventuallyTile.mono fun _ e => ticketFee e.over e.int e.box e.mass) hy
  · intro i
    induction y using Germ.inductionOn
    rw [← Germ.coe_mul]
    exact mem_jet.mpr (h.eventuallyTile.mono fun _ e => dvd_mul_of_dvd_left (e.jet i) _)

lemma hard (h : TileRun S u F t c ε l g) (hh : S.hard)
    (hf : Fit m a p t) (hd : Weighs S.x S.w d) (hy : y ∈ bare u p F) :
    (↑g : Raw μ u) * y ∈ d.lit u F m a (-c-ε) := by
  by_cases hz : (↑g : Raw μ u) = 0
  · rw [hz,zero_mul]
    exact zero_mem _
  obtain ⟨n,hn,e⟩ := ((raw_ne.mp hz).and h.eventuallyTile).exists
  exact Dial.lit_anti (sub_le_iff_le_add.mpr (e.weight hn hh)) (h.dial hf hd hy)

end TileRun

lemma Tiled.hard (h : Tiled S u F t c) (hh : S.hard)
    (hf : Fit m a p t) (hd : Weighs S.x S.w d) :
    parcel u p t F ≤ d.lit u F m a (-c) :=
  enter h d _ fun {_} _ {_ _} e _ hy => e.hard hh hf hd hy

/-- Embeddings lying above a cell, by absolute values. -/
def aboveCell (z : Cell) : Set Emb :=
  {σ | ∃ x ∈ z.region, ∀ a, ‖σ a‖ = x.abv a}

lemma Tile.cap_cell {n : ℕ} {l : μ → ℝ} {f : Poly μ}
    (h : Tile S n F (rise t) (bill premium t) c ε l f)
    (hf : Fit m a p t) (z : Cell) (hz : z.face.rational = noon)
    (hs : aboveCell z ⊆ S.watch) :
    boundAt n (tuck m z.stud (-z.peak (p.1-m) - c - ε - dot S.w l)-p.1) 0 f := by
  let k := -z.peak (p.1-m) - c - ε - dot S.w l
  have hb := bound_integral h.int h.mass
  have hb' : boundAt n (m-p.1) 0 f := hb.mono (le_sub_iff_add_le'.mpr hf.1) le_rfl
  rcases le_total k 0 with hk|hk
  · rw [tuck_nonpos hk]; exact hb'
  intro x e
  by_cases hx : x ∈ z.region
  · obtain ⟨σ,hσ⟩ := arch_emb ((z.rat hx).trans hz)
    rw [← hσ]
    refine (coeff_le_mass ..).trans ((h.watch _ (hs ⟨x,hx,hσ⟩)).trans ?_)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (fac_pos _).le
    have he := z.le_peak (p.1-m) hx
    rw [Voice.sub_apply] at he
    rw [tuck,max_eq_left hk,Voice.sub_apply,Voice.sub_apply,Voice.smul_apply,z.stud_mem hx]
    dsimp [k]
    linarith only [he]
  · simpa [cap,tuck,z.stud_not hx] using hb' x e

lemma TileRun.soft {l : μ → ℝ} {g : ℕ → Poly μ} {y : Raw μ u}
    (h : TileRun S u F t c ε l g)
    (z : Cell) (hz : z.face.rational = noon) (hs : aboveCell z ⊆ S.watch)
    (hf : Fit m a p t) (hd : Weighs S.x S.w d) (hy : y ∈ bare u p F) :
    (↑g : Raw μ u) * y ∈ (d.plus (.pin z.stud)).lit u F m a (-z.peak (p.1-m) - c - ε) := by
  rw [Dial.lit_plus]
  let k := -z.peak (p.1-m) - c - ε - dot S.w l
  refine le_blend (a := dot S.w l) (b := k) (d.lit _ _ _ _) _ (by dsimp [k]; linarith) ⟨h.dial hf hd hy,?_⟩
  have hg := Dial.lit_le (h.dial hf hd hy)
  rw [Dial.lit_pin z.stud_pos]
  refine mem_deck.mpr ⟨deck_over hg,?_,deck_rect hg⟩
  have hb : (↑g : Raw μ u) ∈ bound u (tuck m z.stud k - p.1) :=
    mem_bound'.mpr fun _ _ hε => h.eventuallyTile.mono fun _ e =>
      (e.cap_cell hf z hz hs).mono le_rfl hε.le
  have hv := bound_mul (book_bound hy) (book_rect hy) hb
  rw [add_sub_cancel] at hv
  rwa [mul_comm]

lemma Tiled.soft (h : Tiled S u F t c)
    (z : Cell) (hz : z.face.rational = noon) (hs : aboveCell z ⊆ S.watch)
    (hf : Fit m a p t) (hd : Weighs S.x S.w d) :
    parcel u p t F ≤ (d.plus (.pin z.stud)).lit u F m a (-z.peak (p.1-m) - c) :=
  enter h _ _ fun {_} _ {_ _} e _ hy => e.soft z hz hs hf hd hy

def hardToll (d : Dial μ) (v : Poly μ → ℝ) (hv : ∀ f, Good f → v f ≤ 0) : Toll μ where
  dial := d
  price := 0
  credit _ := 0
  charge := v
  mono := fun _ _ _ => le_rfl
  shift _ _ _ := by simp
  bound := hv _

def softToll (m : Pin) (d : Dial μ) (z : Cell) (hz : z.face.rational = noon)
    (v : Poly μ → ℝ) (hv : ∀ f, Good f → v f ≤ h f) : Toll μ where
  dial := d.plus (.pin z.stud)
  price := LinearMap.fst ..
  credit p := -z.peak (p.1-m)
  charge := v
  mono := fun _ _ h => h.1
  shift p s w := by
    rw [show z.peak ((p + fee s w).1 - m) = z.peak (p.1-m) + s from z.peak_shift (fun x hx => by
      simp [fee,H_arch ((z.rat hx).trans hz)]
      ring)]
    change _ = _ - s
    ring
  bound := hv _

theorem Pays.hard {v : Poly μ → ℝ} (h : Pays S v) (hu : (u : Filter ℕ) ≤ atTop)
    (hh : S.hard) (hd : Weighs S.x S.w d)
    (hv : ∀ f, Good f → v f ≤ 0) :
    (hardToll d v hv).Sound u m a := by
  intro p t hf
  filter_upwards [h.tiled hu t] with F h
  change _ ≤ d.lit _ _ _ _ (0 - bill v t)
  rw [zero_sub]
  exact h.hard hh hf hd

theorem Pays.soft {v : Poly μ → ℝ} (hp : Pays S v) (hu : (u : Filter ℕ) ≤ atTop)
    (z : Cell) (hz : z.face.rational = noon) (hs : aboveCell z ⊆ S.watch)
    (hd : Weighs S.x S.w d)
    (hv : ∀ f, Good f → v f ≤ h f) :
    (softToll m d z hz v hv).Sound u m a :=
  fun {_ _} hf => (hp.tiled hu _).mono fun _ h => h.soft z hz hs hf hd

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
