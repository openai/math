module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Loupe
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Needle

/-!
# Wide enough to bake, also when reserving x-price

Derive a single width floor sufficing for late-generation flints (independent of subinterval).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

structure Tempered (q : Floor K) (S : Finset (Place ℚ)) (k : ℝ)
    (x y : ℕ) (d : Paint K) (c : ℝ) (f : Flint K) : Prop where
  high : Pier .nil q k x y d c
  short : f.short
  affordable : f.b < c
  inset : Lit q (hem x (k*c)) y (d - f.fee S k x)
  bake : Bake q (hem x (k*c)) (f.inputD S k x y d)

def Kiln (q : Floor K) (S : Finset (Place ℚ)) (k r C : ℝ) : Prop :=
  ∀ ⦃x y d c⦄, Pier .nil q C x y d c →
    k*c + S.card*(r*c) ≤ q.w d x ∧
    ∀ ⦃b⦄, 0 < b → b < c →
      ∃ f, Tempered q S k x y d c f ∧
        Plateau q (hem x (k*c)) x y d f b ∧
        Bake q (hem x (k*c)) (d - toll K S x (r*c) + f.mark x y)

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
lemma Needle.sash {ρ t H} {F : Seam K} (h : Needle F ρ t H) (s : 2*ρ < Real.log 2) :
    F.Sash (t-ρ) (t+ρ) H :=
  ⟨h.nn, by linarith [h.rad], h.height.le, by linarith, h.hi,
    fun _ z => by obtain ⟨l,u⟩ := abs_le.mp (h.span z); constructor <;> linarith⟩

variable {q : Floor K} {S : Finset (Place ℚ)} {k r c : ℝ} {x y : ℕ} {d : Paint K}

private lemma baked {F : Seam K} {u}
    (allow : q.P.Allows F u (F.flip.mass - -q.w d y))
    (nn : 0 ≤ F)
    (n : x ≠ y) (h : Lit q (hem x (k*c)) y d)
    (room : k*c + u ≤ q.w d x) :
    Bake q (hem x (k*c)) (d + seam x y F) :=
  Bake.seam n allow h.rect (by
    rw [hem_self]
    exact room.trans (le_add_of_nonneg_right (Seam.mass_nonneg nn)))
    (by rw [hem_away n.symm]; linarith) (fun i _ => h.hot i)

private lemma baked_fee {F : Seam K} {u v}
    (allow : q.P.Allows F u (F.flip.mass - -q.w d y))
    (nn : 0 ≤ F) (hu : 0 ≤ u)
    (n : x ≠ y) (h : Lit q (hem x (k*c)) y d)
    (room : k*c + u + S.card * v ≤ q.w d x) :
    Bake q (hem x (k*c)) (d - toll K S x v + seam x y F) :=
  baked (by simpa [toll,tack_eq,n.symm] using allow) nn n
    (h.sub_toll (by rw [hem_self]; linarith)) (by rwa [floor_w_sub_toll,le_sub_iff_add_le])

lemma kiln (q : Floor K) (S : Finset (Place ℚ)) (kk : 0 ≤ k) (kr : k ≤ r) :
    ∀ᶠ C in atTop, Kiln q S k r C := by
  have z : 0 < Real.log 2 := by positivity
  let ρ := Real.log 2 / 32
  have pos : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA⟩ := late q.P pos
  obtain ⟨B,hB⟩ := late q.P (show 0 < ρ / 4 by positivity)
  let M := max (max A B) 0
  have m := show 0 ≤ M from le_max_right ..
  have a := hA.mono (show A ≤ M from le_trans (le_max_left ..) (le_max_left ..))
  have d := hB.mono (show B ≤ M from le_trans (le_max_right ..) (le_max_left ..))
  have rr := kk.trans kr
  filter_upwards [eventually_ge_atTop (k+M+S.card*r)] with C high x y w c h
  have cn := h.nonneg
  have room : k*c + M*c + S.card*(r*c) ≤ q.w w x := by
    refine le_trans ?_ h.room_x
    rw [← mul_assoc, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right high cn
  have pv : 0 ≤ S.card*(r*c) := by positivity
  have mc := mul_nonneg m cn
  refine ⟨by linarith, fun {b} bp bc => ?_⟩
  have kc : k ≤ C := by
    exact le_trans (le_add_of_nonneg_right m)
      ((le_add_of_nonneg_right (by positivity : 0 ≤ S.card*r)).trans high)
  have pier := h.lower cn (mul_le_mul_of_nonneg_right kc cn)

  obtain ⟨H,go,hc⟩ := exists_between bc
  have hn := (bp.trans go).le
  obtain ⟨t,⟨F,hF,cF⟩,⟨P,hP,cP⟩⟩ :=
    ((a H (bp.trans go) (-q.w w y)).and (d (H-b) (by linarith) (-q.w w y))).exists
  let f : Flint K := ⟨F,_,_,H,hF.sash (by unfold ρ; linarith),hF.height⟩
  have price : S.card*(k*H) ≤ S.card*(r*c) :=
    mul_le_mul_of_nonneg_left (mul_le_mul kr hc.le hn rr) (by positivity)
  have mini := mul_le_mul_of_nonneg_left hc.le m
  refine ⟨f,⟨pier,?_,hc,pier.lit.sub_toll (by
      change _ + S.card*(k*H) ≤ _
      rw [hem_self]; linarith),
    baked_fee cF hF.nn (mul_nonneg m hn) pier.ne pier.lit (by
      change _ + S.card*(k*H) ≤ _; linarith)⟩, ?_,
    baked_fee cF hF.nn (mul_nonneg m hn) pier.ne pier.lit (by linarith)⟩
  · change (t+ρ)-(t-ρ) ≤ _
    unfold ρ; linarith
  · have base := baked cP hP.nn pier.ne pier.lit
      (by rw [mul_sub]; linarith [mul_nonneg m bp.le])
    refine ⟨P,F-P,hP.nn,sub_nonneg.mpr ?_, (add_sub_cancel ..).symm, base, t-ρ/4,t+ρ/4,t-ρ/2,t+ρ/2,
      by dsimp [f]; linarith, by linarith, by dsimp [f]; linarith, ?_, by linarith, by linarith, ?_⟩

    · intro s
      by_cases e : P s = 0
      · rw [e]; exact hF.nn s
      rw [hF.peak ((hP.span e).trans (by linarith only [pos]))]
      exact (hP.hi s).trans (sub_le_self _ bp.le)
    · exact (hP.sash (by unfold ρ; linarith only [z])).span
    · rintro s ⟨l,h⟩
      change b ≤ F s - P s
      rw [hF.peak (abs_le.mpr ⟨by linarith only [l], by linarith only [h]⟩)]
      exact le_sub_comm.mp (hP.hi s)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
