module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Slot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Tape
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# A track of slots on which to record signals

Slots in a single radial direction with a fixed base twist. Index windows
by absolute depths [a,b]; can prepend to negative depths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio Function LinearMap

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric E.R D) (e : ℝ →+o D) (K : Set D) (d : D)

structure Track : Prop where
  reg : F.RadReg e K
  pos : F.Pos
  finite (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    E.length ((F.slot (insert (e t) K) (d-e a)).cycles 0) ≠ ⊤
  van (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : (F.slot (insert (e t) K) (d-e a)).Van 1

namespace Track

variable {a b c r : ℝ}

abbrev box (a b : ℝ) := F.slot (insert (e (b-a)) K) (d-e a)

lemma up (h : a ≤ b) : d-e b ≤ d-e a :=
  sub_le_sub_left (e.monotone' h) _

omit [IsOrderedAddMonoid D] in
lemma top_eq : d-e b = d-e a-e (b-a) := by rw [map_sub]; abel

lemma incTo (h : a ≤ b) (k : b ≤ c) :
    F.To (insert (e (c-b)) K) (d-e b) (insert (e (c-a)) K) (d-e a) := by
  refine F.insertTo K (map_nonneg e (sub_nonneg.mpr k))
    (map_nonneg e (sub_nonneg.mpr (h.trans k))) (up _ _ h) ?_
  rw [← top_eq, ← top_eq]

lemma cutTo (h : a ≤ b) (k : b ≤ c) :
    F.To (insert (e (c-a)) K) (d-e a) (insert (e (b-a)) K) (d-e a) :=
  F.shortenTo e K _ (sub_nonneg.mpr h) (sub_le_sub_right k _)

variable {F e K d}
variable (tr : Track F e K d)

include tr

lemma ses0 (h : a ≤ b) (k : b ≤ c) :
    SES (incTo F e K d h k).map.f (cutTo F e K d h k).map.f where
  inj := by
    apply (tr.reg.monic (sub_nonneg.mpr h)).insert_injective
      (map_nonneg e (sub_nonneg.mpr k)) (map_nonneg e (sub_nonneg.mpr (h.trans k)))
    · exact eq_sub_iff_add_eq.mp (top_eq e d)
    · rw [← top_eq, ← top_eq]
  ex := F.exact_segment (map_nonneg e (sub_nonneg.mpr h)) (top_eq _ _) (Set.subset_insert ..) _ _
  surj := Fabric.To.same_surj _

lemma sections (h : a ≤ b) (k : b ≤ c) :
    SES ((incTo F e K d h k).map.cycles 0) ((cutTo F e K d h k).map.cycles 0) := by
  have ses := tr.ses0 h k
  have seq := DC.Short.ofSES ses
  constructor
  · exact fun _ _ e => Subtype.ext (ses.inj (congrArg Subtype.val e))
  · intro z
    constructor
    · intro hz
      obtain ⟨u,hu,eq⟩ := seq.lift z.2.1 (congrArg Subtype.val hz)
      exact ⟨⟨u,hu,seq.cycle hu (by rw [eq]; exact z.2.2)⟩,Subtype.ext eq⟩
    · rintro ⟨u,rfl⟩
      exact Subtype.ext (ses.zero _)
  · intro z
    obtain ⟨u,hu⟩ := (seq.exact_H_δ 0 1 rfl ((F.slot _ _).mkH 0 z)).mp
      ((tr.van b (sub_nonneg.mpr k)).elim ..)
    obtain ⟨w,rfl⟩ := (tr.pos.slot _ _).bij.2 u
    exact ⟨w,(tr.pos.slot _ _).inj hu⟩

lemma seq (h : a ≤ b) (k : b ≤ c) :
    range ((incTo F e K d h k).map.cycles 0) = ker ((cutTo F e K d h k).map.cycles 0) :=
  Submodule.ext fun z => ((tr.sections h k).ex z).symm

lemma plenty (a : ℝ) : Plenty F e K (d-e a) := by
  intro u v hu hv
  obtain ⟨b,rfl⟩ : ∃ b, u = b-a := ⟨u+a,by simp⟩
  obtain ⟨c,rfl⟩ : ∃ c, v = c-a := ⟨v+a,by simp⟩
  exact (tr.sections (sub_nonneg.mp hu) (by simpa using hv : b ≤ c)).surj

lemma plenty_here : Plenty F e K d := by simpa using tr.plenty 0

variable {p : ℕ} [Fact p.Prime] {l : Lit p F e}

variable (l K d) in
def song (h : a ≤ b) :
    Light p →+* Module.End E.R ((box F e K d a b).cycles 0) :=
  volume l K (d-e a) (sub_nonneg.mpr h)

def tape (speed : l.Speed) : Tape E where
  V a b := (box F e K d a b).cycles 0
  finite h := tr.finite _ (sub_nonneg.mpr h)
  inc h k := (incTo F e K d h k).map.cycles 0
  cut h k := (cutTo F e K d h k).map.cycles 0
  injective h k := (tr.sections h k).inj
  surjective h k := (tr.sections h k).surj
  ses h k := tr.seq h k
  shift h := Set.range (song K d l h)
  via_pre := by
    intro a b c r h k u v lt
    rw [← tr.seq h k, tr.seq u v]
    obtain ⟨f,hf⟩ := Tone.slide p (sub_nonneg.mpr k) (by linarith only [lt] : r-b < c-a)
    refine ⟨song K d l (h.trans k) (Light.lift f), ⟨_,rfl⟩,
      tone_passes speed tr.reg (tr.plenty a) (sub_nonneg.mpr u) (sub_le_sub_right v _)
        f (fun x => (hf x).1) (fun x => (hf x).2.2.le), ?_⟩
    have zero := tone_stops speed K (d-e b) (sub_nonneg.mpr k) f (fun x => (hf x).1)
      (fun x => (hf x).2.1.le)
    unfold song volume at *
    rw [range_le_ker_iff, sing_natural l (F.seen_insert _ (sub_nonneg.mpr k)) _ (up e d h),zero,comp_zero]
  via_post := by
    intro a b c r h k u v lt
    rw [tr.seq u v]
    obtain ⟨f,hf⟩ := Tone.slide p (sub_nonneg.mpr u)
      (by linarith only [lt] : c-a < r-a-(b-a))
    refine ⟨song K d l (h.trans k) (Light.lift f), ⟨_,rfl⟩, ?_,
      tone_kernel speed tr.reg (d-e a) (sub_nonneg.mpr h) (sub_le_sub_right k _)
        f (fun x => (hf x).1) (fun x => (hf x).2.2.le)⟩
    have zero := tone_stops speed K (d-e a) (sub_nonneg.mpr u) f (fun x => (hf x).1)
      (fun x => (hf x).2.1.le)
    unfold song volume at *
    rw [range_le_ker_iff, ← sing_natural l _ (F.seen_insert _ (sub_nonneg.mpr u)) le_rfl,zero,zero_comp]

end Track
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
