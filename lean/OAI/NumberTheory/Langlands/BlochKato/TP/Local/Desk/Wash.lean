module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Tone

/-! # Reading costs on pages, upper bounds for a latch -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable (D : Desk) [D.Cursor]

/-- Reading costs on a framed page. -/
class Wash : Prop where
  seek {G : Coef} {p : Needle} {c w s} {v : D.Folio G} :
    D.Frame p.x w c → v ∈ D.sheet c →
      D.seek p s G v ∈ D.sheet (c+w • D.waste p)
  cut {G : Coef} {x c s} {v : D.Folio G} :
    Dry c → v ∈ D.sheet c → D.cut x s G v ∈ D.sheet c

variable {D} [D.Wash] {G : Coef} {v : D.Folio G} {p : Needle}

theorem Room.seek {i d s} (h : Room i d v.val) :
    Room i d (D.seek p s G v).val := by
  obtain ⟨_,h,hv⟩ := h
  exact ⟨_,h.bump ((Mist.waste p).smul _),Wash.seek ⟨h.dry,rfl⟩ hv⟩

theorem Room.tail {i d s} (h : Room i d v.val) :
    Room i d (v - D.seek p s G v).val := by
  obtain ⟨c,h,hv⟩ := h
  rcases le_total 0 (D.roofline p.x c) with hw|hw
  · exact ⟨_,h.bump ((Mist.waste p).smul _),
      AddSubgroup.sub_mem _ (D.turn (le_add_of_nonneg_right
        (smul_nonneg hw (D.waste_nonneg p))) hv)
        (Wash.seek (p := p) (s := s) (v := v) ⟨h.dry,rfl⟩ hv)⟩
  · rw [Frame.gone (v := v) ⟨h.dry,rfl⟩ hw hv,map_zero,sub_zero]
    exact Room.zero

theorem read_out {x s t} (ho : D.Out x p) (hv : v ∈ D.initial x t) :
    D.seek p s G v ∈ D.initial x t := by
  obtain ⟨_,h,hv⟩ := get_frame hv
  exact (h.add (.smul _ (.waste p)) (by simp [ho.waste])).initial
    (Wash.seek ⟨h.dry,rfl⟩ hv)

theorem tone_seek (D : Desk) [D.Cursor] [D.Wash] (x a s) :
    Tone x.1 (D.seek (stamp x a) s) ((readFee a * D.ref x) • Pin.H) := by
  intro _ _ _ hc hv
  rw [mul_comm,mul_smul,map_smul,map_smul,fare_H]
  exact D.sheet_mono (add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (D.waste_stamp x a) (D.ref_pos x).le))
      (Wash.seek (p := stamp x a) (hc.frame x) hv)

theorem tone_cut (D : Desk) [D.Cursor] [D.Wash] (x s) :
    Tone x.1 (D.cut x s) 0 := by
  intro _ _ _ hc hv; rw [map_zero, add_zero]; exact Wash.cut hc.dry hv

namespace Latch

variable (g : Latch)

/-- Ambient projection remainder-reader on the latch. -/
abbrev see (D : Desk) [D.Cursor] (s) := D.seek g.needle s

/-- Capped at the y aperture. -/
def cap (D : Desk) [D.Cursor] (s) := D.cut g.y (D.ref g.y) * g.see D s

def toll : ℝ :=
  (g.n:ℝ)⁻¹ * g.needle.k + (g.needle.k+1)/g.n

omit [D.Cursor] [D.Wash] in
private theorem fee :
    D.waste g.needle ≤ g.toll • D.H g.i + (g.n:ℝ)⁻¹ • D.top g.y := by
  rw [waste,dust,needle_n,needle_i,needle_z,smul_add,add_assoc,smul_smul,
    toll, add_smul ((g.n:ℝ)⁻¹*g.needle.k) _ (D.H g.i),add_comm]
  exact add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (D.dress_tail g) (inv_nonneg.mpr g.np.le))

theorem see_sheet {s w c} (hc : D.Frame g.x w c) (hw : 0 ≤ w) (hv : v ∈ D.sheet c) :
    g.see D s G v ∈ D.sheet (c+D.fare g.i ((w*g.toll) • Pin.H)+(w/g.n) • D.top g.y) := by
  rw [add_assoc,map_smul,fare_H,mul_smul,div_eq_mul_inv,mul_smul,
    ← smul_add w (g.toll • D.H g.i) ((g.n:ℝ)⁻¹ • D.top g.y)]
  exact D.sheet_mono (add_le_add le_rfl (smul_le_smul_of_nonneg_left g.fee hw))
    (Wash.seek (p := g.needle) hc hv)

theorem apart' : g.x ≠ g.y := fun h => g.apart (congrArg Prod.snd h)

theorem y_cost {w u s} (hx : v ∈ D.initial g.x w) (hy : v ∈ D.initial g.y u) :
    g.see D s G v ∈ D.initial g.y (u+w/g.n) := by
  rcases le_total w 0 with hw|hw
  · rw [initial_zero hx hw,map_zero]; exact AddSubgroup.zero_mem _
  obtain ⟨_,fx,fy,hv⟩ := get_two g.apart' hx hy
  exact ⟨_, g.see_sheet fx hw hv,
    by simp [roofline_add,fy.roof]⟩

theorem no_cap {w u s} (hx : v ∈ D.initial g.x w) (hy : v ∈ D.initial g.y u)
    (hw : u+w/g.n ≤ D.ref g.y) : g.cap D s G v = g.see D s G v :=
  cut_fix.mpr (D.initial_mono _ hw (g.y_cost hx hy))

theorem cap_tone (s) : Tone g.i (g.cap D s) ((D.ref g.x * g.toll) • Pin.H) := by
  intro G c v hc hv
  let u := D.ref g.x / g.n
  let d := c+D.fare g.i ((D.ref g.x * g.toll) • Pin.H)
  have hf : D.Frame g.y (D.ref g.y) d := (hc.frame _).fee ..
  have hv' : g.cap D s G v ∈ D.sheet (d+u • D.top g.y) :=
    Wash.cut (hf.dry.add (.smul _ (.top _))) (g.see_sheet (hc.frame _) (D.ref_pos _).le hv)
  have h : g.cap D s G v ∈ D.initial g.y (D.ref g.y) :=
    D.cut_initial g.y _ (g.see D s G v)
  have fit : D.fit g.y (d+u • D.top g.y) (D.ref g.y) = d := by
    simp [fit,roofline_add,hf.roof]
    rw [neg_smul u (D.top g.y), add_neg_cancel_right]
  simpa only [fit] using sheet_fit hv' h

theorem cap_mark (s) : Mark g.i (g.cap D s) ((D.ref g.x * g.toll) • Pin.H) := by
  have hx : g.x ∈ ({g.x,g.y} : Set Q) := by simp
  have hy : g.y ∈ ({g.x,g.y} : Set Q) := by simp
  refine ⟨g.cap_tone s,_,?_,?_, (Foot.cut hy _).mul (Foot.seek (.latch hx hy) s)⟩
  · exact Set.Finite.insert _ (Set.finite_singleton _)
  · simp

omit [D.Wash]

theorem cap_fix {s} (hx : v ∈ D.initial g.x s) (hy : v ∈ D.initial g.y (D.ref g.y)) :
    g.cap D s G v = v := by
  change D.cut _ _ G (D.seek g.needle s G v) = _
  rw [(seek_fix (p := g.needle)).mpr hx,cut_fix.mpr hy]

variable [D.Mobile]

theorem cap_cut (v : D.Folio G) (s) :
    g.cap D s G (D.cut g.y (D.ref g.y) G v) = g.cap D s G v := by
  refine Eq.symm (seek_eq (p := stamp g.y 0) |>.mpr ?_)
  erw [← map_sub]
  exact seek_low (p := g.needle) (D.out_stamp g.apart' _) (D.cut_final ..)

theorem cap_nest (v : D.Folio G) (s t) :
    g.cap D s G (g.cap D t G v) = g.cap D (min s t) G v := by
  rw [show g.cap D t G v = D.cut g.y (D.ref g.y) G (g.see D t G v) from rfl,g.cap_cut]
  exact congrArg (D.cut g.y (D.ref g.y) G) seek_nest

theorem cap_initial (v : D.Folio G) (s) :
    g.cap D s G v ∈ D.initial g.x s :=
  seek_high (D.out_stamp g.apart' 0) (D.seek_initial g.needle s v)

end Latch
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
