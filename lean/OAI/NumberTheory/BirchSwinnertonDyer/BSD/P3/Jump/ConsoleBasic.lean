module

public import OAI.NumberTheory.BirchSwinnertonDyer.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Pitch.Pitch

/-! # Elementary console of one marker

The projection and rewrite operations for a single marker; some useful
derived rules on polynomial frequency and jet support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat FM Marker
attribute [-simp] End.one_def End.mul_def

structure Console (K : Type*) [Zero K] [One K] [Inv K] (R : Type*) [Ring R]
    (u : Pitch) where
  stereo : Stereo K R
  good : K → Prop
  laws : stereo.Laws u good
  one : good 1
  rev : Bool

namespace Console

variable {K : Type*} [Zero K] [One K] [Inv K] {u : Pitch}

section Ring

variable {R : Type*} [Ring R] (k : Console K R u)

def P := k.stereo.proj k.rev
def rewrite := k.stereo.repl k.rev
def shift := k.rewrite 1
def tay (a : K) (d : ℝ) := k.rewrite a (u.head d)
def low := k.tay 0

def flip : Console K R u := { k with rev := !k.rev }

@[simp] lemma flip_flip : k.flip.flip = k := by simp [flip]

def ring : Subring R := Subring.closure {x | ∃ a I, x = k.rewrite a I}

lemma ring_le (S : Subring R) : k.ring ≤ S ↔ ∀ a I, k.rewrite a I ∈ S := by
  rw [ring,Subring.closure_le]
  exact ⟨fun h _ _ => h ⟨_,_,rfl⟩,by rintro h _ ⟨a,I,rfl⟩; exact h a I⟩


lemma rewrite_mem (a I) : k.rewrite a I ∈ k.ring :=
  (k.ring_le _).mp le_rfl a I

lemma tay_mem (a d) : k.tay a d ∈ k.ring := k.rewrite_mem _ _
lemma shift_mem (I) : k.shift I ∈ k.ring := k.rewrite_mem _ _
lemma low_mem (d) : k.low d ∈ k.ring := k.tay_mem _ _

lemma P_eq (I) : k.P I = k.low I.snd - k.low I.fst := k.laws.proj_eq ..

lemma P_mem (I) : k.P I ∈ k.ring :=
  k.P_eq I ▸ sub_mem (k.low_mem _) (k.low_mem _)

def Central (a : R) : Prop := ∀ b ∈ k.ring, Commute a b

lemma central_of {a} (h : ∀ c I, Commute a (k.rewrite c I)) : k.Central a := by
  have le : k.ring ≤ Subring.centralizer {a} :=
    (k.ring_le _).mpr fun c I => Subring.mem_centralizer_iff.mpr
      (by rintro _ rfl; exact h c I)
  exact fun _ hb => Subring.mem_centralizer_iff.mp (le hb) a rfl

lemma P_span : k.P u.span = 1 := k.laws.proj_span _

lemma low_eq (d) : k.low d = k.P (u.head d) := k.laws.tay_zero ..

lemma tay_absorb (c) {d e} (h : d ≤ e) :
    k.tay c d * k.tay c e = k.tay c d :=
  k.laws.tay_absorb _ _ h

lemma flip_P (I) : k.flip.P (u.flipI I) = k.P I := k.laws.proj_flip ..


-- Projection rules, as for Ops.
lemma P_zero {I : NonemptyInterval ℝ} (h : I.length = 0) : k.P I = 0 := by
  rw [P_eq, sub_eq_zero.mp h, sub_self]

lemma P_add {I J K : NonemptyInterval ℝ} (hi : I.fst = K.fst) (hj : J.snd = K.snd)
    (h : I.snd = J.fst) : k.P I + k.P J = k.P K := by
  rw [P_eq,P_eq,P_eq,h,hi,hj,add_comm,sub_add_sub_cancel]

lemma low_absorb {d e} (h : d ≤ e) : k.low d * k.low e = k.low d := k.tay_absorb _ h

lemma low_absorb' {d e} (h : d ≤ e) : k.low e * k.low d = k.low d :=
  k.laws.tay_absorb' _ _ h

lemma low_comm (d e) : Commute (k.low d) (k.low e) := by
  unfold Commute SemiconjBy
  rcases le_total d e with h | h
  · rw [k.low_absorb h,k.low_absorb' h]
  · rw [k.low_absorb' h,k.low_absorb h]

lemma P_comm (I J) : Commute (k.P I) (k.P J) := by
  rw [P_eq,P_eq]
  apply Commute.sub_left <;> apply Commute.sub_right <;> apply low_comm

lemma P_absorb {I J} (h : I ≤ J) : k.P J * k.P I = k.P I := by
  rw [P_eq,P_eq,sub_mul,mul_sub,mul_sub,k.low_absorb' h.2,
    k.low_absorb' (I.fst_le_snd.trans h.2), k.low_absorb h.1,
    k.low_absorb (h.1.trans I.fst_le_snd), sub_self, sub_zero]

lemma P_idem (I) : IsIdempotentElem (k.P I) := k.P_absorb le_rfl

lemma P_mul_zero {I J : NonemptyInterval ℝ} (h : I.snd ≤ J.fst) :
    k.P I * k.P J = 0 := by
  have h' := I.fst_le_snd.trans h
  rw [P_eq,P_eq,sub_mul,mul_sub,mul_sub,k.low_absorb h,k.low_absorb h',
    k.low_absorb (h.trans J.fst_le_snd), k.low_absorb (h'.trans J.fst_le_snd),
    sub_self, sub_self, sub_self]

lemma shift_tay {I} (hi : I ≤ u.span) : k.shift I * k.tay 1 I.length = k.shift I :=
  k.laws.repl_tay hi (.inr k.one)

lemma tay_shift {I} (hi : I ≤ u.span) : k.tay 1 I.length * k.shift I = k.tay 1 I.length :=
  k.laws.tay_repl hi (.inr k.one)

lemma shift_absorb {I J} (hi : I ≤ u.span) (hj : J ≤ u.span) (h : I.length ≤ J.length) :
    k.shift I * k.shift J = k.shift I := by
  rw [← k.shift_tay hi, ← k.tay_absorb 1 h, mul_assoc, mul_assoc, k.tay_shift hj]

lemma tay_flip_one (ho : (1 : K)⁻¹ = 1) (d) :
    k.tay 1 d * k.flip.tay 1 d = k.tay 1 d := by
  have hi := (u.flipI_le _).mpr (u.head_le d)
  have e := k.laws.repl_flip (b := k.rev) hi k.one
  rw [ho, u.flipI_flipI] at e
  change k.flip.tay _ _ = _ at e
  rw [e]
  exact k.shift_absorb (u.head_le d) hi (by simp)

end Ring

variable {C : Type*} [Category* C] [Abelian C] {X : C}
    (k : Console K (End X) u)

/-- Frequency interval. -/
def band (I) := reach (k.P I)

/-- Frequency through d. -/
def deg (d) := k.band (u.head d)

/-- Jet kernel. -/
def van (c d) := dead (k.tay c d)

variable {I J : NonemptyInterval ℝ} {d e : ℝ} {c : K} {x : El X}

lemma mem_band : x ∈ k.band I ↔ k.P I ❯ x = x :=
  mem_reach_idem (k.P_idem _)

lemma mem_deg : x ∈ k.deg d ↔ k.low d ❯ x = x := by rw [low_eq]; exact k.mem_band

lemma mem_van : x ∈ k.van c d ↔ k.tay c d ❯ x = 0 := mem_dead

lemma apply_P (I x) : k.P I ❯ x ∈ k.band I := act_mem_reach _ _

lemma apply_low (d x) : k.low d ❯ x ∈ k.deg d := by rw [low_eq]; exact k.apply_P _ _

lemma band_mono : Monotone k.band := by
  intro I J h
  have h' : k.P J * k.P I = k.P I := k.P_absorb h
  refine FM.le_iff.mpr fun {x} hx => k.mem_band.mpr ?_
  obtain ⟨x,rfl⟩ := mem_reach.mp hx
  rw [← mul_act,h']

lemma head_mono {u : Pitch} : Monotone u.head :=
  fun _ _ h => ⟨le_rfl,max_le_max le_rfl (min_le_min le_rfl h)⟩

lemma deg_mono : Monotone k.deg := k.band_mono.comp head_mono


lemma van_anti (c) : Antitone (k.van c) := by
  intro _ _ h
  refine FM.le_iff.mpr fun {x} hx => k.mem_van.mpr ?_
  rw [← k.tay_absorb c h, mul_act, k.mem_van.mp hx, map_zero]

lemma band_span : k.band u.span = ⊤ := by
  apply top_unique
  exact FM.le_iff.mpr fun {x} _ => k.mem_band.mpr (by rw [P_span,one_act])

lemma band_zero (h : I.length = 0) : k.band I = ⊥ := by
  have he : k.P I = 0 := k.P_zero h
  exact FM.ext_iff.mpr fun {x} => by simp [k.mem_band,he,eq_comm]

lemma deg_bot (h : d ≤ 0) : k.deg d = ⊥ :=
  k.band_zero (by rw [Pitch.length_head, Pitch.clip, max_eq_left ((min_le_right ..).trans h)])

lemma deg_top (h : u.aperture ≤ d) : k.deg d = ⊤ := by
  have he : u.head d = u.span := by
    ext <;> simp [Pitch.clip,h,u.aperture_pos.le]
  rw [deg,he,k.band_span]

lemma apply_tay (c d x) : k.tay c d ❯ x ∈ k.deg d := by
  have he : k.P (u.head d) * k.tay c d = k.tay c d :=
    k.laws.proj_repl (u.head_le _) (.inl rfl)
  rw [deg,k.mem_band,←mul_act,he]

lemma tay_fix (c) (h : x ∈ k.deg d) : k.tay c d ❯ x = x := by
  have he : k.tay c d * k.P (u.head d) = k.P (u.head d) :=
    k.laws.repl_proj (u.head_le _) (.inl rfl)
  rw [← k.mem_band.mp h, ←mul_act, he]


lemma sub_tay (c d x) : x - k.tay c d ❯ x ∈ k.van c d := by
  rw [k.mem_van,map_sub,k.tay_fix _ (k.apply_tay ..),sub_self]

lemma detect (hx : x ∈ k.deg d) (hv : x ∈ k.van c d) : x = 0 :=
  (k.tay_fix _ hx).symm.trans (k.mem_van.mp hv)

lemma van_top (c) (h : d ≤ 0) : k.van c d = ⊤ := by
  refine top_unique (FM.le_iff.mpr fun {x} _ => k.mem_van.mpr ?_)
  simpa [k.deg_bot h] using k.apply_tay c d x

lemma van_bot (c) (h : u.aperture ≤ d) : k.van c d = ⊥ := by
  apply bot_unique
  refine FM.le_iff.mpr fun {x} hx => ?_
  simp [k.detect (by simp [k.deg_top h]) hx]

lemma apply_shift (h : I ≤ u.span) (x) : k.shift I ❯ x ∈ k.band I := by
  have he : k.P I * k.shift I = k.shift I := k.laws.proj_repl h (.inr k.one)
  rw [k.mem_band, ←mul_act, he]

lemma shift_fix (h : I ≤ u.span) (hx : x ∈ k.band I) : k.shift I ❯ x = x := by
  have he : k.shift I * k.P I = k.P I := k.laws.repl_proj h (.inr k.one)
  rw [← k.mem_band.mp hx, ←mul_act, he]


lemma sub_shift (h : I ≤ u.span) (x) : x - k.shift I ❯ x ∈ k.van 1 I.length := by
  rw [k.mem_van,map_sub,←mul_act,k.tay_shift h,sub_self]

lemma shift_eq (h : I ≤ u.span) {y} (hy : y ∈ k.band I)
    (he : x - y ∈ k.van 1 I.length) : k.shift I ❯ x = y := by
  have hz : k.shift I ❯ (x - y) = 0 := by rw [← k.shift_tay h, mul_act,k.mem_van.mp he,map_zero]
  rwa [map_sub, k.shift_fix h hy, sub_eq_zero] at hz

lemma shift_back (hi : I ≤ u.span) (hj : J ≤ u.span) (h : I.length ≤ J.length)
    (hx : x ∈ k.band I) :
    k.shift I ❯ k.shift J ❯ x = x := by
  rw [← mul_act, k.shift_absorb hi hj h, k.shift_fix hi hx]

lemma band_le_deg (hi : I ≤ u.span) : k.band I ≤ k.deg I.snd :=
  k.band_mono ⟨hi.1, le_trans (le_min hi.2 le_rfl) (le_max_right ..)⟩


lemma band_eq (I) : k.band I = k.deg I.snd ⊓ k.van 0 I.fst := by
  apply FM.ext_iff.mpr
  intro x
  rw [FM.mem_inf,k.mem_band,k.mem_deg,k.mem_van,k.P_eq]
  change _ ↔ _ ∧ k.low I.fst ❯ x = 0
  refine ⟨fun hx => ?_,fun ⟨ha,hb⟩ => by rw [sub_act,ha,hb,sub_zero]⟩
  have h : k.low I.fst * (k.low I.snd - k.low I.fst) = 0 := by
    rw [low,mul_sub,k.tay_absorb 0 I.fst_le_snd,k.tay_absorb _ le_rfl, sub_self]
  have hz : k.low I.fst ❯ x = 0 := by rw [← hx, ←mul_act, h, zero_act]
  rw [sub_act,hz,sub_zero] at hx
  exact ⟨hx,hz⟩

lemma flip_band (I) : k.flip.band (u.flipI I) = k.band I := by
  rw [band, flip_P]; rfl

lemma flip_deg (d) : k.flip.deg (u.aperture - d) = k.van 0 d := by
  by_cases hl : d ≤ 0
  · rw [k.van_top _ hl,k.flip.deg_top (by linarith)]
  by_cases hr : u.aperture ≤ d
  · rw [k.van_bot _ hr,k.flip.deg_bot (by linarith)]
  let I : NonemptyInterval ℝ := ⟨(d,u.aperture),le_of_not_ge hr⟩
  have e : u.head (u.aperture - d) = u.flipI I := by
    ext <;> simp [I]
    exact u.clip_eq (by linarith) (by linarith)
  rw [deg, e, flip_band, band_eq, k.deg_top (show u.aperture ≤ I.snd from le_rfl), top_inf_eq]

lemma flip_van_zero (d) : k.flip.van 0 (u.aperture - d) = k.deg d := by
  rw [← k.flip.flip_deg, flip_flip, sub_sub_cancel]

lemma flip_van_one (ho : (1 : K)⁻¹ = 1) (d) : k.flip.van 1 d = k.van 1 d := by
  have h := k.tay_flip_one ho d
  have h' := k.flip.tay_flip_one ho d
  rw [flip_flip] at h'
  refine FM.ext_iff.mpr fun {x} => ?_
  rw [k.mem_van,k.flip.mem_van]
  exact ⟨fun e => by rw [← h,mul_act,e,map_zero],
    fun e => by rw [← h',mul_act,e,map_zero]⟩


def Stable (S : Subobject X) : Prop := k.ring ≤ stabilizer S

lemma stable_of {S : Subobject X} (h : ∀ c I, Pres (k.rewrite c I) S) : k.Stable S :=
  (k.ring_le _).mpr h

variable {k}

namespace Central
variable {a : End X} (h : k.Central a)
include h

lemma P (I) : Commute a (k.P I) := h _ (k.P_mem I)
lemma tay (c d) : Commute a (k.tay c d) := h _ (k.tay_mem c d)
lemma low (d) : Commute a (k.low d) := h _ (k.low_mem d)
lemma shift (I) : Commute a (k.shift I) := h _ (k.shift_mem I)

lemma band (hx : x ∈ k.band I) : a ❯ x ∈ k.band I :=
  Sends.reach_of_comm (h.P I) hx
lemma deg (hx : x ∈ k.deg d) : a ❯ x ∈ k.deg d :=
  h.band hx
lemma van (hx : x ∈ k.van c d) : a ❯ x ∈ k.van c d :=
  Sends.dead_of_comm (h.tay c d) hx

lemma reach : k.Stable (reach a) :=
  fun _ hb => Sends.reach_of_comm (h _ hb).symm
lemma dead : k.Stable (dead a) :=
  fun _ hb => Sends.dead_of_comm (h _ hb).symm

end Central


namespace Stable
variable {S T : Subobject X}

lemma mem (h : k.Stable S) {a} (ha : a ∈ k.ring) : Pres a S := h ha

lemma inf (h : k.Stable S) (h' : k.Stable T) : k.Stable (S ⊓ T) :=
  fun _ ha => Sends.inf (h.mem ha) (h'.mem ha)

lemma top : k.Stable ⊤ := fun _ _ _ _ => FM.mem_top _

variable (h : k.Stable S)
include h

lemma P (I) : Pres (k.P I) S := h.mem (k.P_mem I)
lemma tay (c d) : Pres (k.tay c d) S := h.mem (k.tay_mem c d)
lemma low (d) : Pres (k.low d) S := h.mem (k.low_mem d)
lemma shift (I) : Pres (k.shift I) S := h.mem (k.shift_mem I)

end Stable

variable (k) {Y : C}

def Matches (l : Console K (End Y) u) (f : X ⟶ Y) :=
  ∀ c I, Links f (k.rewrite c I) (l.rewrite c I)

variable {k}

lemma Central.matches {a : End X} (h : k.Central a) : k.Matches k (End.coeHom a) :=
  fun c I => links_comm.mpr (h _ (k.rewrite_mem c I))

namespace Matches

variable {l : Console K (End Y) u} {f : X ⟶ Y} (h : k.Matches l f)
include h

lemma shift (I) : Links f (k.shift I) (l.shift I) := h 1 I
lemma tay (c d) : Links f (k.tay c d) (l.tay c d) := h c _
lemma low (d) : Links f (k.low d) (l.low d) := h 0 _
lemma P (I) : Links f (k.P I) (l.P I) := by
  rw [k.P_eq,l.P_eq]
  exact (h.low _).sub (h.low _)


lemma band (hx : x ∈ k.band I) : ap f x ∈ l.band I := (h.P I).reach_mem hx
lemma deg (hx : x ∈ k.deg d) : ap f x ∈ l.deg d := h.band hx
lemma van (hx : x ∈ k.van c d) : ap f x ∈ l.van c d := (h.tay _ _).dead_mem hx

end Matches

variable (k) [Length C]

def Sized : Prop :=
  ∀ ⦃I⦄, I ≤ u.span → size (k.band I) = I.length / u.aperture * len X

variable {k}

lemma Sized.deg (h : k.Sized) (d) :
    size (k.deg d) = u.clip d / u.aperture * len X := by
  rw [Console.deg,h (u.head_le _),Pitch.length_head]

lemma Sized.van (h : k.Sized) (c d) :
    size (k.van c d) = len X - u.clip d / u.aperture * len X := by
  have hr : reach (k.tay c d) = k.deg d := by
    refine FM.ext_iff.mpr fun {x} => ?_
    rw [mem_reach]
    exact ⟨by rintro ⟨_,rfl⟩; exact k.apply_tay _ _ _,
      fun hx => ⟨_,k.tay_fix c hx⟩⟩
  rw [← h.deg d, ← hr, eq_sub_iff_add_eq]
  exact size_kernel_add_rk (End.coeHom (k.tay c d))

end Console
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
