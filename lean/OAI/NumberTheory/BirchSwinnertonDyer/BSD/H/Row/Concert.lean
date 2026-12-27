module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stereo

/-!
# Pinning in the window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Mat _root_.Filter Filter Topology
open scoped Classical

section
variable {J K I α β : Type} [Field K] {m : Hub J K}
  {A B C D A' B' : Shape J}

namespace Pulse

variable {r : Pulse m}

open scoped ENNReal

def box (f : I → ℤ) (i : I) : Matrix Unit Unit ℤ := Matrix.of fun _ _ => f i

theorem box_apply (f : I → ℤ) (i : I) :
    cloth (K:=K) (J:=J) (box f i) = (↑(f i) : J → K) • 1 := by
  ext _ ⟨⟩ ⟨⟩; simp [cloth,box]

def solo (r : Pulse m) (f : I → ℤ) : r.Mono I where
  ink i := ↑(f i)
  ok i := by rw [← box_apply]; exact ok_cloth ..

end Pulse
end

namespace Venue

open H2 CategoryTheory

variable {O J K R : Type} [Nonempty O] [Field K] {G : Menu O} [CommRing R] [CharZero R]
  {X A B C : G.rig R}

variable {v : Venue J K G R} {a b : ℕ}

open Pulse
abbrev mode (v : Venue J K G R) {d : ℝ} (hd : 0 < d) : Pulse v.hub := ⟨v.axis,d,hd⟩

variable {L : Law}
  {p : Copies X L.a A} {q : Copies X L.b B} {x u y}
  {h : ℝ} (win : v.Test L h p q x u y)

include win

theorem Test.perform
    (T : Fin L.m → ℤ) (s : Fin L.m → Matrix (Fin L.b) (Fin L.a) ℤ)
    (eq : ∀ i k j, s i k j = L.M i k j + T i * L.W k j)
    {d : ℝ} {hd : 0 < d} (t : (v.mode hd).Tune (Fin L.m)) :
    earnings v.axis (v.lot B) d u (v.pen p q L.W) (raise h y) *
        t.price (root v.hub) (root v.hub) ((v.mode hd).solo T).scalar ≤
      wt X * (t.price (v.hub.here _) (v.hub.here _) (fun i => cloth (s i)) +
        ∑ i, Real.exp (-h/d) * L.b * t.note i) := by
  have k i :
      catchMat (slot _) (slot _) (v.relay p q) (cloth (s i)) =
        v.pen p q (L.M i) + ((v.mode hd).solo T).ink i • v.pen p q L.W := by
    rw [relay_pen]
    exact v.pen_ratio _ _ _ _ _ _ (eq i)
  apply (contraction t _ win.hu (win.hy.raise h) (v.limited_pen ..)
    (fun _ => v.limited_pen ..) (v.limited_relay ..) (fun _ => ok_cloth ..) k).trans

  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (win.relay hd) (t.nonneg ..)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (win.cheap i hd) (t.nonneg ..)

omit win

/-- Quantitative thermal law. -/
theorem concert
    (T : Fin L.m → ℤ) (s : Fin L.m → Matrix (Fin L.b) (Fin L.a) ℤ)
    (eq : ∀ i k j, s i k j = L.M i k j + T i * L.W k j)
    {w a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (music : ∀ d (hd : 0 < d), ∃ (P : Type) (g : Stereo v.hub P) (S : Format P (Fin L.m)),
      g.Control (v.mode hd) S w ∧
      g.play (v.mode hd) S (fun i => cloth (box T i)) = ENNReal.ofReal a ∧
      g.play (v.mode hd) S (fun i => cloth (s i)) = ENNReal.ofReal b)
    (hm : 1 ≤ M) (hk : L.k = 1-M⁻¹)
    (hc : L.c = ((b^w⁻¹ + L.m * (Real.exp (-M) * L.b)^w⁻¹)^w/a +
      Real.exp (-M) * L.b)*(1-L.k)) :
    v.raw.Obeys L := by
  have hm' : 0 < M := by linarith
  refine obeys_test L (by rw [hk]; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hm))
    (fun {h X A B p q x u y} win => ?_)
  let d := h/M
  have hd : 0 < d := div_pos win.pos hm'
  have e : -h/d = -M := by
    apply (div_eq_iff hd.ne').mpr; unfold d; field_simp
  obtain ⟨P,g,S,wg,pe,be⟩ := music d hd
  simp_rw [box_apply] at pe
  obtain ⟨c,hc',k,t,l,r⟩ := play_pin wg ((v.mode hd).sound (fun i => ok_cloth _ (s i)))
    (((v.mode hd).solo T).sound) ha hb be pe q.pos (-h)
  change c ≤ (b^w⁻¹ + _ * (Real.exp (-h/d) * L.b)^w⁻¹)^w at k
  rw [e,Fintype.card_fin] at k
  have wx := wt_pos X
  have bound : earnings v.axis (v.lot B) d u (v.pen p q L.W) (raise h y) ≤ wt X * (c/a) := by
    apply le_of_mul_le_mul_right _ ((div_pos ha hc').trans_le l)
    rw [mul_assoc (wt X)]
    refine (win.perform T s eq t).trans (mul_le_mul_of_nonneg_left (r.trans ?_) wx.le)
    exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left l (by positivity))
  rw [show -L.k*h=d-h by rw [hk]; unfold d; ring]
  apply (ramp win.hy win.hu (v.limited_pen ..) hd (div_le_self win.pos.le hm)).trans
  rw [hc,hk,e,q.wt_eq]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (bound.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right k ha.le) wx.le))
    le_rfl) hd.le).trans_eq ?_
  unfold d; ring

/-- The division test, at a venue where inverse integers are cheap. -/
theorem division (i : Fin L.m) (n : ℕ) (a : J → K) (ha : v.hub.Small a)
    (han : a*n=1) (eq : ∀ k j, L.M i k j = n * L.W k j) (hk : L.k=0) (hc : L.c=0) :
    v.raw.Obeys L := by
  refine obeys_test L hk.ge (fun {h X A B p q x u y} win => ?_)
  rw [hc,hk, neg_zero, zero_mul,zero_mul, curve,win.hu.raise_zero, gain.vanishes]
  · have h := (Band.push_mono (a • 1) (win.sub i)).trans (win.hy.small ha)
    rwa [Band.push_push,smul_mm,one_mm,v.pen_multiple p q _ _ _ eq,← mul_smul,han,one_smul] at h

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
