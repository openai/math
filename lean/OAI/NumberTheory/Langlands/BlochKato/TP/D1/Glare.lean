module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Kiln
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Tiny

/-!
# Early seam geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open Real (exp)
open scoped _root_.Topology

def fan := Real.log 2 / 5

lemma arc_fan : arc ≤ fan := by
  unfold arc fan; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

lemma fan_pos : 0 < fan := arc_pos.trans_le arc_fan

variable {K : Type} [Group K] [TopologicalSpace K]

def Flint.flip (f : Flint K) : Flint K :=
  ⟨_,_,_,_,f.sash.flip,mul_pos (Real.exp_pos _) f.pos⟩

structure Glare (g : Gauge K) (l h H k c : ℝ) : Prop where
  sash : g.F.Sash l h H
  high : 0 < H
  live : 0 < g.F
  span : h - l ≤ 2*fan
  height : exp h * H < g.δ
  hop : exp h * c < g.δ
  cheap : k * (exp h * H) ≤ g.δ / 2
  src : 0 ≤ c

namespace Glare
variable {g : Gauge K} {l h H k c : ℝ} (r : Glare g l h H k c)

def flint : Flint K := ⟨_,_,_,_,r.sash,r.high⟩

include r
lemma pos : 0 < g.δ := (mul_pos (Real.exp_pos _) r.high).trans r.height

lemma back : Hop r.flint.flip c g.δ := by
  refine ⟨r.src,r.height,?_⟩
  change c < exp (-h) * g.δ
  rw [Real.exp_neg,lt_inv_mul_iff₀ (Real.exp_pos _)]
  exact r.hop
end Glare

variable {r H k c δ : ℝ}

lemma glare (rc : r ≤ fan) (k : ℝ) (n : 0 ≤ c) (p : 0 < δ) (H) :
    ∀ᶠ lag in atBot, ∀ F : Seam K, Needle F r lag H →
      Glare ⟨δ,F⟩ (lag-r) (lag+r) H k c := by
  have e : Tendsto (fun lag => exp (lag+r)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  filter_upwards [
    (e.mul_const H).eventually (gt_mem_nhds (by simpa using p)),
    (e.mul_const c).eventually (gt_mem_nhds (by simpa using p)),
    ((e.mul_const H).const_mul k).eventually (ge_mem_nhds (show _ < δ/2 by simpa using half_pos p))]
    with lag h t w F m
  have : 2*r < Real.log 2 := by unfold fan at rc; linarith [m.rad]
  exact ⟨m.sash this,m.height,m.pos,by linarith,h,t,w,n⟩

lemma fan_triad (f : Flint K) (n : f.short) {F G : Seam K} {lag}
    (m : Needle F arc lag H)
    (u : Needle G fan (lag - ((f.l + f.h)/2)) (exp f.h * (f.b + H))) :
    Triad f.e F G := by
  rw [triad_iff]
  intro z w hz hw
  obtain ⟨l,h⟩ := f.sash.span z hz.ne'
  rw [u.peak]
  · exact mul_le_mul (Real.exp_le_exp.mpr h) (add_le_add (f.sash.le z) (m.hi w))
      (add_pos hz hw).le (Real.exp_pos _).le
  · obtain ⟨a,b⟩ := abs_le.mp (m.span hw.ne')
    unfold arc at a b
    unfold Flint.short at n
    change |-z.1.toAdd + w.1.toAdd - _| ≤ _
    rw [abs_le]
    unfold fan
    constructor <;> linarith

variable {p q : Gauge K → Prop}

lemma Vanish.imp (v : Vanish r p) (i : ∀ g, p g → q g) : Vanish r q :=
  fun δ d H h => (v δ d H h).mono fun _ e F n => i _ (e F n)

lemma Vanish.and (v : Vanish r p) (w : Vanish r q) : Vanish r (fun g => p g ∧ q g) :=
  fun δ d H h => ((v δ d H h).and (w δ d H h)).mono fun _ ⟨f,g⟩ F n => ⟨f F n,g F n⟩

lemma Vanish.glare_exists (rc : r ≤ fan) (k : ℝ) (n : 0 ≤ c) :
    Vanish r (fun g : Gauge K => ∃ l h H, Glare g l h H k c) :=
  fun _ d H _ => (glare rc k n d H).mono fun _ e F m => ⟨_,_,_,e F m⟩

variable [IsTopologicalGroup K] [CompactSpace K]

lemma Vanish.bend (f : Flint K) (n : f.short) (v : Vanish fan p) :
    Vanish arc (fun g => ∃ G, Triad f.e g.F G ∧ p ⟨g.δ,G⟩) := by
  intro δ d H h
  have ht := mul_pos (Real.exp_pos f.h) (add_pos f.pos h)
  have w : Tendsto (fun lag => lag - ((f.l+f.h)/2)) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  filter_upwards [w.eventually (v δ d _ ht)] with lag t F m
  obtain ⟨G,u⟩ := needle_any (K:=K) fan_pos ht (lag - ((f.l+f.h)/2))
  exact ⟨G,fan_triad f n m u,t G u⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
