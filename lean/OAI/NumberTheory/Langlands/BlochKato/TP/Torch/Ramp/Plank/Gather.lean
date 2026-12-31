module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Fill

/-!
# Recovery from many collisions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

namespace Plank

variable {P : Plank a} {s t : ℝ} {ι : Type} [Fintype ι]

def Gain (P : Plank a) (x y : ι → K) (B : ℝ) (v : PinPoint) (p q : Pin) :=
  ∃ b h : ℝ, 0 ≤ b ∧ 0 ≤ h ∧
    (∀ j, v.abv (x j) ≤ Real.exp b) ∧
    (∀ j j', j' ≠ j → v.abv (x j - x j')⁻¹ ≤ Real.exp b) ∧
    (∀ j, v.abv (x j - y j) ≤ Real.exp (-h)) ∧
    p v - B*h + P.η*(3*b+7*Pin.H v) ≤ q v

theorem gather [Nonempty ι] (hu : (u : Filter ℕ) ≤ atTop)
    (seq : s = P.η / Fintype.card ι)
    (ht : 0 ≤ t) (rt : Ruler t) {B} (bg : B ≤ t-s)
    {x y : ι → K} (inj : Function.Injective x)
    (cost : ∀ v, p v ≤ q v ∨ P.Gain x y B v p q) :
    (⨅ j, ((deck u F p a ⊓ P.wood u (x j) s) ⊔
            (deck u F p a ⊓ P.wood u (y j) t))) ≤ deck u F q a := by
  intro z hz
  let hj := AddSubgroup.mem_iInf.mp hz
  have hd : z ∈ deck u F p a := (sup_le (inf_le_left (a:=deck u F p a)) inf_le_left) (hj (Classical.ofNonempty))
  refine mem_deck.mpr ⟨deck_over hd,(mem_bound_film hu).mpr ?_,deck_rect hd⟩
  intro ε he
  have ev : ∀ᶠ n in u, ∀ j, ∃ f, rectAt n 0 a f ∧ boundAt n p ε f ∧
      factor P.i P.m (x j) (ticks n s) ∣ film z n - f ∧
      factor P.i P.m (y j) (ticks n t) ∣ f := by
    rw [eventually_all]
    intro j
    obtain ⟨w,⟨_,hx⟩,w',⟨hw,hy⟩,eq⟩ := AddSubgroup.mem_sup.mp (hj j)
    rw [show w = z - w' from eq ▸ (add_sub_cancel_right ..).symm, ← film_ok z, ← film_ok w',
      ← Germ.coe_sub] at hx
    rw [← film_ok w'] at hy
    filter_upwards [mem_wood.mp hx,mem_wood.mp hy,mem_rect_film.mp (deck_rect hw),
      (mem_bound_film hu).mp (deck_bound hw) ε he]
      with n hx hy hr hb using ⟨_,hr,hb,hx,hy⟩
  have pos : 0 < (Fintype.card ι : ℝ) := by positivity
  have rs : Ruler s := seq ▸ P.thin_ruler.div_nat _
  have hs : 0 < s := seq ▸ div_pos P.thin pos
  filter_upwards [mem_rect_film.mp (deck_rect hd),
    (mem_bound_film hu).mp (deck_bound hd) ε he,
    P.eventually_late.filter_mono hu,ev,(rt.ticks ht).filter_mono hu,(rs.ticks hs.le).filter_mono hu]
    with n hr hf hn e ht' hs'
  refine bound_iff.mpr fun v => ?_
  rcases cost v with le|c
  · exact (bound_iff.mp hf v).mono
      (mul_le_mul_of_nonneg_left (add_le_add le le_rfl) (fac_pos n).le)
  obtain ⟨b,h,hb,hh,hx,hc,hy,le⟩ := c
  have size : (Fintype.card ι : ℝ) * ticks n s = n.factorial * P.η := by
    rw [hs', mul_left_comm, seq, mul_div_cancel₀ _ pos.ne']
  have sz : Fintype.card ι * ticks n s = P.d n := by
    apply (Nat.cast_injective (R:=ℝ))
    rw [hn.eq,Nat.cast_mul,size]
  refine (Cost.recover (a:=n.factorial * (p v + ε * speck v)) (l:=ticks n t)
    _ P.many x y inj (hn.deg hr) sz.ge hb hh hx hc hy ?_).mono ?_
  · intro j
    obtain ⟨f,hf,bf,dx,dy⟩ := e j
    exact ⟨f,hn.deg hf,bound_iff.mp bf v,dx,dy⟩
  · rw [ink_w,size,ht',hs',← mul_sub]
    have kt : 0 < ticks n s :=
      Nat.cast_pos.mp (hs'.symm ▸ mul_pos (fac_pos _) hs)
    have le' : (Fintype.card ι : ℝ) ≤ n.factorial * P.η :=
      size ▸ le_mul_of_one_le_right pos.le (by exact_mod_cast kt)
    linarith only [
      mul_le_mul_of_nonneg_right le' (Pin.H_nonneg v),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bg (fac_pos n).le) hh,
      mul_le_mul_of_nonneg_left le (fac_pos n).le]

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
