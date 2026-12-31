module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Manifest
public import OAI.NumberTheory.Langlands.BlochKato.SW.Life

/-!
# The bill valuation

A tag consolidates leak units on its seats (sum, in fact unique
partition). Bill values use band and axis averages with different
normalizing factors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]

abbrev Receivable (_g : Layout d.input R A) := Bill B.C.split R A

def route (g : Layout d.input R A) (b : Receivable g) (y : ℝ) : Tag g → ℝ
  | .inl r => b.2.1 r (loc g r y) / g.s.L
  | .inr (a,p) => b.2.2 a p / logPrime p

namespace Manifest

variable (M L)

def track (t : Tag g) : W.Air (Box n) :=
  fun a i z => ∑ s, if M.tag s = t then L.d s a i z else 0

def current (b : Receivable g) : W.Air ℝ :=
  fun a i z => ∑ s, route g b (a.y z) (M.tag s) * tr (L.d s a i z)

structure Pays (b : Receivable g) (c : ℝ) : Prop where
  tight : H.Tight (M.current L b)
  eq : c = H.value (M.current L b) - block n * b.1

lemma current_add (b c) : M.current L (b+c) = M.current L b + M.current L c := by
  have r y t : route g (b+c) y t = route g b y t + route g c y t :=
    by rcases t with _|⟨_,_⟩ <;> exact add_div ..
  funext a i z
  simp [current,r,add_mul,Finset.sum_add_distrib]

lemma current_smul (b) (k : ℝ) : M.current L (k • b) = k • M.current L b := by
  have r y t : route g (k • b) y t = k * route g b y t :=
    by rcases t with _|⟨_,_⟩ <;> exact mul_div_assoc ..
  funext a i z
  simp [current,r,mul_assoc,Finset.mul_sum]

lemma pays_charge (c : ℝ) : M.Pays L (Bill.charge c) (-(block n * c)) := by
  have e : M.current L (Bill.charge c) = 0 := by
    have r y t : route g (Bill.charge c) y t = 0 := by
      rcases t with _|⟨_,_⟩ <;> exact zero_div _
    funext; simp [current,r]
  constructor
  · rw [e]; exact .zero
  · have u := Deck.Tight.value_mul (Deck.Tight.zero (D:=H.toDeck) (W:=W)) 0
    rw [e]
    simp only [zero_mul] at u
    change _ = H.value (fun _ _ _ => 0) - block n * c
    rw [u, zero_sub]

variable {M L}
variable {a b : Receivable g} {x y : ℝ}

lemma Pays.add (p : M.Pays L a x) (q : M.Pays L b y) : M.Pays L (a+b) (x+y) := by
  constructor
  · rw [current_add]; exact p.tight.add q.tight
  · rw [p.eq,q.eq,current_add,Prod.fst_add]
    have e : H.value (_ + _) = _ := p.tight.value_add q.tight
    rw [e]; ring

lemma Pays.smul (p : M.Pays L a x) (k : ℝ) : M.Pays L (k • a) (k*x) := by
  constructor
  · rw [current_smul]; exact p.tight.mul_left k
  · rw [p.eq,current_smul,Prod.smul_fst,smul_eq_mul]
    have e : H.value (k • M.current L a) = _ := p.tight.value_mul k
    rw [e]; ring

namespace Valid

variable (v : M.Valid) (l : L.Nice)
include v l

lemma track (t) : H.Tight (M.track L t) := by
  refine Deck.Tight.sum _ (f:= fun s a i z => if M.tag s = t then L.d s a i z else 0)
    fun s _ => ?_
  split
  · exact l.tight v.hall _
  · exact .zero

lemma mono (p : M.Pays L a x) (q : M.Pays L b y) (h : Bill.Le g a b) : x ≤ y := by
  have bn : 0 ≤ block n := by unfold block; positivity
  rw [p.eq,q.eq]
  refine sub_le_sub (p.tight.value_mono q.tight fun c i z =>
      Finset.sum_le_sum fun s _ => ?_) (mul_le_mul_of_nonneg_left h.1 bn)
  by_cases hz : z ∈ (H.seat s).life c
  · refine mul_le_mul_of_nonneg_right ?_
      (Complex.nonneg_iff.mp (l.pos ..).trace_nonneg).1
    rcases t : M.tag s with r|⟨u,j⟩
    · exact div_le_div_of_nonneg_right
        (h.2.1 r _ ((v.band t).span hz.2.1)) v.layout.scale.L_pos.le
    · exact div_le_div_of_nonneg_right (h.2.2 u j (v.axis t).mem) (logPrime_pos _).le
  · rw [l.off _ _ _ _ hz,tr_zero,mul_zero,mul_zero]

def bank (v : M.Valid) (l : L.Nice) : Bank g where
  pay := M.Pays L
  zero := by
    have := M.pays_charge L 0
    rw [mul_zero,neg_zero] at this
    exact this
  add := Pays.add
  smul := Pays.smul
  mono := mono v l

end Valid

lemma current_track {t} {f : ℝ → ℝ}
    (e : ∀ y t', route g a y t' = if t' = t then f y else 0) :
    M.current L a = fun c i z => f (c.y z) * tr (M.track L t c i z) := by
  funext c i z
  simp [current, track,e,tr_sum,Finset.mul_sum,ite_mul,apply_ite tr,mul_ite]

lemma current_band (r) (f) : M.current L (Bill.band r f) =
    fun c i z => f (loc g r (c.y z)) / g.s.L * tr (M.track L (.inl r) c i z) := by
  refine current_track (f:=fun y => f (loc g r y) / g.s.L) ?_
  rintro y (s|⟨a,p⟩)
  · by_cases e : s = r <;> simp [route,Bill.band,e]
  · simp [route,Bill.band]

lemma current_axis (p) (a) (u) : M.current L (Bill.axis p a u) =
    fun c i z => u / logPrime p * tr (M.track L (.inr (a,p)) c i z) := by
  refine current_track (f:=fun _ => u / logPrime p) ?_
  rintro y (s|⟨b,q⟩)
  · simp [route,Bill.axis]
  · by_cases h : q = p
    · by_cases e : b = a <;> simp [route,Bill.axis,h,e]
    · simp [route,Bill.axis,h]

variable {t : Tag g} {c : Patch} {i : W.I} {z : W.X c i}

lemma track_off (l : L.Nice) (h : ∀ s, M.tag s = t → z ∉ (H.seat s).life c) :
    M.track L t c i z = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  split
  · exact l.off _ _ _ _ (h s ‹_›)
  · rfl

namespace Valid

variable (v : M.Valid) (l : L.Nice)
include v l

lemma track_band {r} (ne : c ≠ .rel) : M.track L (.inl r) c i z = 0 :=
  track_off l fun _ t hz => ne (hz.1.trans (v.band t).patch)

omit v in
lemma track_mask {r} {u : W.X .rel i} (h : ¬Patch.rel.Mask u) :
    M.track L (.inl r) .rel i u = 0 :=
  track_off l fun _ _ hz => h hz.2.2

lemma track_axis {a} {p : B.C.split} (ne : c ≠ .axis (bit (g.axis a).side) p.val) :
    M.track L (.inr (a,p)) c i z = 0 :=
  track_off l fun _ t hz => ne (hz.1.trans (v.axis t).patch)

lemma track_eq {s} (ts : M.tag s = t) (hz : z ∈ (H.seat s).life c) :
    M.track L t c i z = L.d s c i z := by
  rw [Manifest.track, Finset.sum_eq_single_of_mem s (Finset.mem_univ _), ite_eq_left ts]
  intro s' _ ne
  split
  · rename_i ts'
    apply l.off
    intro hz'
    apply ne
    rcases t with r|⟨a,p⟩
    · exact (v.cover ((v.band ts).span hz.2.1)).unique ⟨ts',hz'.2.1⟩ ⟨ts,hz.2.1⟩
    · exact (v.assign _ (v.axis ts).mem).unique ts' ts
  · rfl

end Valid
end Manifest

end OAI.NumberTheory.Langlands.BlochKato.SW
