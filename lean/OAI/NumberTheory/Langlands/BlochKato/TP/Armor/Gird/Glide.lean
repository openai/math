module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Etch
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Mark.Twine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Cover

/-!
# P-side roll laws: gliding, twist, triangle and commutations
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Scale Filter CX Fabric Point.Transfer

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type} {S : Stage K} {p : ℕ} [Fact p.Prime]
    (T : Zoom S.E) {D : Finset (Place ℚ)}
variable {J : Type} [Fintype J] [DecidableEq J] {ρ : AbsGal ℚ → Matrix J J ℤ_[p]}
variable {x y : ℕ} {E : HS I K} {e : RowSeq I (Seam K)}
    {r : HD I K} {r' : RowSeq I (Paint K)}

lemma Gird.glides (hw : Gird S ρ D) :
    (fly (I:=I) T ρ).Glides (Envoy D) where
  smaller {x y E G r s u} hf hg hle h l l' := by
    apply Matrix.ext; intro j k
    have hle' := ((draw G).le (draw E)).mp hle
    have nn := (draw_zero.le (draw G)).mp hg.nonneg
    have a := edge T ρ x y hf.nonneg (draw E) (draw r) j k
    have a' := a.cut (cart_edge x y hg.nonneg (draw G)) h (by
      filter_upwards [nn, hle'] with n nn hle i
      exact edgeCover _ _ _ (nn i) (hle i))
    refine a'.pay_eq (edge T ρ x y hg.nonneg (draw G) (draw s) j k) l l' ?_
    filter_upwards [hw.envoy hf (draw E) (draw r), hw.envoy hg (draw G) (draw s),
      hle'] with n f g hle i l l'
    obtain ⟨_, _, _, hs⟩ := (g i).1
    rw [crop_at (edgeCover _ _ _ hs.nonneg (hle i))]
    have t := ((f i).2.restrict hs.nonneg (hle i)).pay l
    exact Matrix.ext_iff.mpr (t.unique ((g i).2.pay l') (hw.fort.spark _) hw.sound hf.ne hs) j k
  flip {x y E r s} hf hg h l := by
    apply Matrix.ext; intro j k
    have hc := cart_edge x y hf.nonneg (draw E)
    have a := edge T ρ x y hf.nonneg (draw E) (draw r)
    have cf n i : (pairCell S p n).Covers {seam y x (turn (reps E n i))} {seam x y (reps E n i)} :=
      ofRevCover _ _ _ _
    have b q := (edge T ρ y x hg.nonneg (draw E).turn (draw s) j q).cleave hc h cf
    have ab := Etch.sum (fun q => (b q).comp (a q k))
    refine ab.eq_pay (Etch.mid T p hc j k) l ?_
    filter_upwards [hw.envoy hf (draw E) (draw r),
      hw.envoy hg (draw E).turn (draw s)] with n f g i l
    have hx := (f i).2.reverse (g i).2 hw.sound (clips_digits S p _ Bool)
      (hw.fort.spark _) hf.ne (f i).1 j k
    refine hx.trans ?_
    split <;> simp

lemma Gird.pass {L : Type} [Fintype L] [DecidableEq L] {σ : AbsGal ℚ → Matrix L L ℤ_[p]}
    (hw : Gird S ρ D) (hv : Gird S σ D) :
    (fly (I:=I) T ρ).Pass (fly T σ) (Envoy D) := by
  intro x y u v E G r s hf hg hne h k i j a b
  have hc := (cart_edge u v hg.nonneg (draw G)).insert ((draw E).seam x y) (seam_nonneg hf.nonneg)
  have A := (edge T ρ x y hf.nonneg (draw E) (draw r) i j).cleave hc h
    (fun _ _ => covers_subset _ (by simp))
  have B := (edge T σ u v hg.nonneg (draw G) (draw s) a b).cleave hc k
    (fun _ _ => covers_subset _ (by simp))
  refine (B.comp A).eq_pay (A.comp B) (add_comm ..).le ?_
  have ne : ({x,y} : Finset ℕ) ≠ {u,v} := by
    intro e
    apply hne
    simpa using congrArg (fun t : Finset ℕ => (t : Set ℕ)) e
  filter_upwards [hw.envoy hf (draw E) (draw r), hv.envoy hg (draw G) (draw s)] with n f g l hl
  have hm := (hw.fort.backed (digits p (height p n) Bool)).pair hf.ne hg.ne ne (f l).1 (g l).1
  exact (g l).2.pass hv.sound (g l).1 _
    ((hw.fort.echo _).hears hg.ne (g l).1 (covers_subset _ (by simp)) hm _) _ a b

lemma Gird.commutes (hw : Gird S ρ D)
    {hc : Cart {seam x y E} (fun n i => {seam x y (reps E n i)})}
    {hr : Draw r r'} {w : Big T p {seam x y E} r} {w'}
    (a : Etch T hc hr w w')
    {s} (hf : Envoy D x y E s) (j k : J) :
    w.comp ((fly T ρ).move x y E s j k) =
      (((fly T ρ).move x y E s j k).comp w).pay (add_comm ..).le := by
  have b := edge T ρ x y hf.nonneg (draw E) (draw s) j k
  refine (a.comp b).eq_pay (b.comp a) (add_comm ..).le ?_
  filter_upwards [hw.envoy hf (draw E) (draw s)] with n f i l
  obtain ⟨_, _, _, he⟩ := (f i).1
  exact (f i).2.commutes (hw.fort.spark _) hw.sound hf.ne he _ j k

variable {σ : AbsGal ℚ → Matrix MonoT MonoT ℤ_[p]}
    {ν : AbsGal ℚ → Matrix J J ℤ_[p]}

lemma Gird.factors (hw : Gird S ρ D) (hv : Gird S σ D) (hu : Gird S ν D)
    (hm : ∀ g j k, ν g j k = σ g⁻¹ ((),()) ((),()) * ρ g j k) :
    (fly (I:=I) T ρ).Factors (fly T σ) (fly T ν) (Envoy D) := by
  intro x y E r s v u hf hg hk h l l' j k
  have hc := cart_edge x y hf.nonneg (draw E)
  have a := edge T ρ x y hf.nonneg (draw E) (draw r) j k
  have b := (edge T σ y x hg.nonneg (draw E).turn (draw s) ((),()) ((),())).cleave hc h
    (fun _ _ => ofRevCover _ _ _ _)
  have c := edge T ν x y hk.nonneg (draw E) (draw v) j k
  refine (b.comp a).pay_eq c l l' ?_
  filter_upwards [hw.envoy hf (draw E) (draw r), hv.envoy hg (draw E).turn (draw s),
    hu.envoy hk (draw E) (draw v)] with n f g t i l l'
  obtain ⟨_, _, _, he⟩ := (f i).1
  have k₁ := ((g i).2 ((),()) ((),())).rev_back.comp ((f i).2 j k)
    (hw.fort.spark _) (clips_digits S p _ Bool) hf.ne he (hv.sound.focus _ _ _).rev
    (hw.sound.focus _ _ _) (fun g => hm g j k)
  exact (k₁.pay l).unique (((t i).2 j k).pay l') (hw.fort.spark _)
    (hu.sound.focus _ _ _) hf.ne he

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma Gird.triangle (hw : Gird S ρ D) (rd : S.Ready)
    {z} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    {F G : HS I K} (e0 : 0 ≤ E) (f0 : 0 ≤ F) (g0 : 0 ≤ G)
    (es : E.Short) (fs : F.Short) (gs : G.Short) (ht : HTriad (turn E) F G) :
    (fly T ρ).Triangle (Envoy D) x y z E F G := by
  have hc := (cart_edge x y e0 (draw E)).insert ((draw F).seam y z) (seam_nonneg f0)
  have tri := (Slices.reel_triad (draw E).turn (draw F) (draw G)).mp ht
  have nn := (draw_zero.le (draw E).turn).mp (turn_nonneg.mpr e0)
  have guard : ∀ᶠ n in uf.f, ∀ i,
      (pairCell S p n).Guard {seam y z (reps F n i), seam x y (reps E n i)}
        (seam x z (reps G n i)) := by
    filter_upwards [tri, nn, (draw_zero.le (draw F)).mp f0, (draw_zero.le (draw G)).mp g0,
      es.turn.compact (draw E).turn, fs.compact (draw F), gs.compact (draw G)]
      with n t e f g he hf hg i
    rw [Set.pair_comm, ← Seam.seam_flip]
    exact (rd.weft _).triangle xy.symm yz xz (e i) (f i) (g i) (he i) (hf i) (hg i) (t i)
  refine ⟨T.fleet_guard _ hc ((draw G).seam x z) guard, ?_⟩
  intro r s u w hf he hg cf ce cg l l'
  apply Matrix.ext; intro j k
  have a q := (edge T ρ x y e0 (draw E) (draw s) j q).cleave hc ce
    (fun _ _ => covers_subset _ (by simp))
  have b q := (edge T ρ y z f0 (draw F) (draw r) q k).cleave hc cf
    (fun _ _ => covers_subset _ (by simp))
  have c := (edge T ρ x z g0 (draw G) (draw u) j k).cut hc cg
    (guard.mono fun _ h i => .singleton (h i))
  refine (Etch.sum (fun q => (a q).comp (b q))).pay_eq c l l' ?_
  filter_upwards [hw.envoy he (draw E) (draw s), hw.envoy hf (draw F) (draw r),
    hw.envoy hg (draw G) (draw u), tri, guard] with n e f g t h i l l'
  rw [crop_at (.singleton (h i))]
  exact (e i).2.triangle (f i).2 (g i).2 hw.sound (clips_digits S p _ Bool)
    (hw.fort.echo _) (hw.fort.chevron _) xy yz xz (e i).1 (f i).1 (g i).1 (t i)
    ((hw.fort.backed _).chain xy yz xz (e i).1 (f i).1) _ _ _ l l' j k
