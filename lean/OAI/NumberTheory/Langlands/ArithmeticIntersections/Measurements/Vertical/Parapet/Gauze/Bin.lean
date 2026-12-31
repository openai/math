module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Target

/-!
Component sum estimate for Coarse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable [Finite L] [Finite L']

open Catalyst
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L} {x : Book N}
variable {z : Plane} {b d t s W η ε : ℝ} {q h : ℚ≥0} {D : Pieces → Signal p L}
variable {τ : ℝ}

omit [Finite L] in
private theorem proper (pr : Present c K t s d W D) :
    Proper K.osc (power c.frame q (sum2 D false + sum2 D true)) := by
  have l (a) : K.Live t (sum2 D a) := (pr _).live_center.add (pr _).live_center
  exact (((l _).add (l _)).isHere.isOpen.legal_step
    (x := (0,0)) (q := q) (b := 0)) _ rfl

variable [Nontrivial N] [Process] [Helpers] [GateAPI] [IncrementAPI] [StripAPI]

private theorem field (m : Market z b d s W η ε q h) (a : Apt N)
    (hd : d ≤ 0)
    (hk : K.Good) (pr : Present c K t s d W D)
    (ha : ∀ j, PriceTag c P K (dest a t z) (h*b) (power c.frame h (sum2 D j)) τ)
    {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    total c P K (((Tray.option (q*(b-η)) (power c.frame q
      (sum2 D false + sum2 D true))).stamp (dest a t z)).pair T) ≤
      (total c P K T).shift (↑(ε + size m.R * τ) : EReal) := by
  obtain ⟨A,st⟩ := pr.station hk m.sale.span m.sale.width
  let x := dest a t z
  let C i := cargo c m.R h x (m.g i)
  have hp := st.vehicle.good
  have hf := st.fresh
  obtain ⟨i,_,r,r',l,l',le⟩ := Pad.exists_lease_pair C hp (fun i hi ↦
    charge_haul _ _ a m.sale (hp.kit c) st.wide_pad hd (m.haul i hi)) m.spread
  have g := hp.over hk hf
  have help := charge_parts m.R h a m.short m.long g (P := P)
    (fun j ↦ (st.wide_old j).extend (A.sub_over c K) hk g)
    (fun j ↦ (st.wide_pad j).extend hf.sub_over (hp.kit c) g)
    hd m.crumb m.low_le
  refine credit hk ht (Tray.legal_option.mpr (proper pr)) st.vehicle hf l l' m.tax_nonneg
    (st.haul_back m.R h hk m.tax_nonneg (m.spacing i)) (help.mono m.cost)
    (parts_forth _ _ m.tax_nonneg _ m.transfer) ?_ (by linarith only [le])
  have hp' := hp.tax m.tax
  have hf' := hf.tax m.tax
  have gt := hp'.over hk hf'
  have sub := (A.tax m.tax).sub_over c K
  have hleg := (C (i+1)).legal_over hk hp' hf' st.vehicle.live
  have pleg : ((A.tax m.tax).over c K).Legal
      (parts c m.R h D A.coords x m.f (q*(b-η))) :=
    legal_parts (V := A.coords) _ _
      (fun _ ↦ ((st.vehicle.live _).add (st.vehicle.live _)).extend sub hk gt)
      (fun _ ↦ (hp'.live_over hk hf' _ (hp'.active _)).add
        (hp'.live_over hk hf' _ (hp'.active _))) _ _
  have final := gt.add (hleg.union pleg)
  exact target_price final (fun j ↦ (ha j).extend (sub.trans Kit.sub_add) final)
    (fun _ h ↦ .inr (.inr h)) (fun _ h ↦ .inr (.inl h))
    m.length ((proper pr).extend sub.osc hk.toValid gt.toValid) (m.scores (i+1)) le_rfl

theorem binTag (m : Market z b d s W η ε q h) (a : Apt N)
    (hd : d ≤ 0) {X Y : Signal p L}
    (hk : K.Good) (hx : Catalyst.Split c K t s d W X)
    (hy : Catalyst.Split c K t s d W Y)
    (ix : PriceTag c P K (dest a t z) (h*b) (power c.frame h X) τ)
    (iy : PriceTag c P K (dest a t z) (h*b) (power c.frame h Y) τ) :
    PriceTag c P K (dest a t z) (q*(b-η)) (power c.frame q (X+Y))
      (ε + size m.R * τ) := by
  obtain ⟨D,rfl,rfl,pr⟩ := present_of_split hx hy
  refine ⟨hk, Tray.legal_option.mpr (proper pr), ?_⟩
  intro M _ g H hH hs T ht
  exact field m a hd hH (pr.pull hk g hH hs)
    (by rintro (_|_); exact ix.context g hH hs; exact iy.context g hH hs) ht
end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
