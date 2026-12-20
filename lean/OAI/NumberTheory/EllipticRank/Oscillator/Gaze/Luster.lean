module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Veil
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Twist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt Hearth

namespace Console

variable {E : EC.Env} {A : Arena topS} {V : A.Obj} (c : Console E V) (e : Enamel E)
variable [Oven V]

theorem urn_shade (m b) :
    (c.urn e).shade m b = c.rise (veiled E (frame b) m) := by
  refine Eq.trans ?_ (c.word_bar (playable_veiled E (by brief) m))
  unfold Pot.shade; congr 1
  simp only [urn,veiled]; standardize; rfl

theorem urn_sings : (c.urn e).Sings where
  rays {B C X Y g} s bg x y := by
    have Xb : WideArrow X := by brief
    have Yb : WideArrow Y := by brief
    have g' : Broad g := by brief
    rw [c.urn_ray _ Xb,c.urn_ray _ Yb,c.urn_back _ Xb,c.urn_back _ Yb,
        c.twist_beam Yb g',c.twist_back Yb g']
    have z : hSame (rewind Y g) X := by
      standardize with s
      exact ⟨fun _ _ => (s _ _).mpr,fun _ _ => (s _ _).mp⟩
    exact ⟨c.beam_same z,c.back_same z⟩
  mt b _ s bg := by
    rw [c.urn_mt]
    exact c.twist_fix (by brief) (playable_beacon E (by brief)) (hears_beacon E _) s
  shade m b _ s bg := by
    rw [c.urn_shade]
    exact c.twist_fix (by brief) (playable_veiled E (by brief) m) (hears_veiled E _ _) s

theorem beacon_warm {F} (b : Briefly F) :
    c.WarmOn (codon E) (c.rise (beaconKeys F 1)) :=
  c.warm_word (playable_beacon E b) (hears_beacon E F)

theorem urn_rays : (c.urn e).Rays where
  nested {B C X Y} f x y := by
    rw [c.urn_ray _ (X:=X) (by brief),c.urn_ray _ (by brief),
      c.beam_nested f (by brief) (by brief)]
    rw [← pure_h]
    rtrop [hH_mod (pureRay X)]
  joint {B C X Y} i x y := by
    rw [c.urn_ray _ (X:=joint X Y) (by brief),c.urn_ray _ (X:=X) (by brief),c.urn_ray _ (by brief)]
    exact c.beam_joint i (by brief) (by brief)
  opposite i s x y := by
    rw [c.urn_ray _ (by brief),c.urn_back _ (by brief)]
    exact c.beam_opposite i s (by brief) (by brief)
  ray_nil := by rw [c.urn_ray _ (by brief),c.beam_nil]
  ray_ray X Y x y := by
    rw [c.urn_ray _ (X:=X) (by brief),c.urn_ray _ (by brief)]
    exact (c.beam_warm (by brief)).beam (by brief)
  mt_ray X x b := by
    rw [c.urn_mt,c.urn_ray _ (by brief)]
    exact (c.beacon_warm (by brief)).beam (by brief)
  seed_back h f x b := by
    rw [c.urn_seed,c.urn_back _ (by brief)]
    exact (((c.beacon_warm (by brief)).mono h).add ((c.beam_warm (by brief)).mono f)).back (by brief)
  shade_ray {B X m} i x b := by
    rw [c.urn_shade,c.urn_ray _ (by brief)]
    exact (c.warm_word (playable_veiled E (by brief) m) (hears_veiled E _ _)).ind i (by brief) (by brief)
  seed_distance b := by
    rw [Pot.seed,c.urn_ray _ (by brief)]
    have k := d_add ((c.urn e).mt b) ((c.urn e).mt b) (c.beam (letterbook E)) 0
    simp at k
    have u : hUniform (letterbook E) := by
      standardize; exact (Uniform.snd.comp Uniform.snd).comp Uniform.fst
    rtrop [c.beam_sq (X:=letterbook E) (by brief),u.H_eq,info_letters_bound E]
  shade_distance m s h b := by
    rw [c.urn_mt,c.urn_shade, ← dark_cost E m s h]
    exact c.beacon_veil (by brief) m
