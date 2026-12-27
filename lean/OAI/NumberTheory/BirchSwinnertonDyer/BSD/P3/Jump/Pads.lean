module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Key

/-! # Marker consoles on both scales

Each secondary track has a full console; centers here can be sequences.
All the projection and rewrite rules as well as CRT lift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

namespace Track

variable (t : Track) (p : Nat.Primes) (n : ℕ)

/-- Scale a frequency interval to term n. -/
def scaleI (I : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(t.scale p n * I.fst, t.scale p n * I.snd),
    mul_le_mul_of_nonneg_left I.fst_le_snd (t.scale_pos p n).le⟩

lemma length_scaleI (I) : (t.scaleI p n I).length = t.scale p n * I.length := by
  simp [scaleI, NonemptyInterval.length, mul_sub]

lemma scaleI_span : t.scaleI p n t.ori.span = (t.atN p n).span := by
  ext <;> simp [scaleI, t.aperture]

lemma scaleI_head (d) :
    t.scaleI p n (t.ori.head d) = (t.atN p n).head (t.scale p n * d) := by
  ext <;> simp [scaleI, Ori.clip, t.aperture,
    mul_max_of_nonneg _ _ (t.scale_pos p n).le, mul_min_of_nonneg _ _ (t.scale_pos p n).le]

lemma scaleI_flip (I) : t.scaleI p n (t.ori.flipI I) = (t.atN p n).flipI (t.scaleI p n I) := by
  ext <;> simp [scaleI,t.aperture,mul_sub]


lemma scaleI_le {I} (h : I ≤ t.ori.span) : t.scaleI p n I ≤ (t.atN p n).span := by
  rw [← t.scaleI_span]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (t.scale_pos p n).le,
    mul_le_mul_of_nonneg_left h.2 (t.scale_pos p n).le⟩

lemma scaleI_orig (u : Ori) (I) : (orig u).scaleI p n I = I := by
  ext <;> simp [scaleI]

lemma scaleI_good {c : ℕ → Cp p} {I : NonemptyInterval ℝ}
    (h : I.fst = 0 ∨ ∀ n, ‖c n‖ = 1) :
    (t.scaleI p n I).fst = 0 ∨ ‖c n‖ = 1 :=
  h.imp (fun h => by simp [scaleI,h]) (fun h => h n)

lemma flag_sep (b : Bool) {u v : Ori} (h : u.marker ≠ v.marker) :
    ((mk b u).atN p n).marker ≠ ((mk b v).atN p n).marker := by
  cases b
  · exact h
  · exact (blow_injective p n).ne h

end Track

namespace Window

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C]
    [Length.Complete C] (W : Window p C)

def seqOps (b : Bool) : Ops (ℕ → Cp p) (ℕ → End W.V) where
  proj u I n := W.ops.proj ((Track.mk b u).atN p n) ((Track.mk b u).scaleI p n I)
  repl u c I n := W.ops.repl ((Track.mk b u).atN p n) (c n) ((Track.mk b u).scaleI p n I)

lemma seqProj (b u I n) :
    (W.seqOps b).proj u I n =
    W.ops.proj ((Track.mk b u).atN p n) ((Track.mk b u).scaleI p n I) := rfl

lemma seqRepl (b u c I n) :
    (W.seqOps b).repl u c I n =
    W.ops.repl ((Track.mk b u).atN p n) (c n) ((Track.mk b u).scaleI p n I) := rfl

lemma seqTay (b u c d n) :
    (W.seqOps b).tay u c d n =
    W.ops.tay ((Track.mk b u).atN p n) (c n) ((Track.mk b u).scale p n * d) := by
  unfold Ops.tay; rw [seqRepl,← Track.scaleI_head]

lemma seqLaws (b) : (W.seqOps b).Laws (fun c => ∀ n, ‖c n‖ = 1) where
  proj_eq _ _ := by funext n; simp only [Pi.sub_apply,seqTay,seqProj]; exact W.laws.proj_eq ..
  proj_span u := by
    funext n
    rw [seqProj,(Track.mk b u).scaleI_span]
    exact W.laws.proj_span _
  proj_flip u I := by
    funext n
    simp only [seqProj]
    rw [← W.laws.proj_flip ((Track.mk b u).atN p n), ← Track.scaleI_flip]
    rfl

  tay_zero u d := by
    funext n
    rw [seqTay,seqProj,(Track.mk b u).scaleI_head]
    exact W.laws.tay_zero ..
  tay_absorb _ _ _ _ h := by
    funext n
    simp only [Pi.mul_apply,seqTay]
    exact W.laws.tay_absorb _ _ (mul_le_mul_of_nonneg_left h (Track.scale_pos ..).le)
  tay_absorb' _ _ _ _ h := by
    funext n
    simp only [Pi.mul_apply,seqTay]
    exact W.laws.tay_absorb' _ _ (mul_le_mul_of_nonneg_left h (Track.scale_pos ..).le)
  proj_repl h hc := by
    funext n
    simp only [Pi.mul_apply,seqRepl,seqProj]
    exact W.laws.proj_repl (Track.scaleI_le _ _ _ h) (Track.scaleI_good _ _ _ hc)
  repl_proj h hc := by
    funext n
    simp only [Pi.mul_apply,seqRepl,seqProj]
    exact W.laws.repl_proj (Track.scaleI_le _ _ _ h) (Track.scaleI_good _ _ _ hc)
  repl_tay h hc := by
    funext n
    simp only [Pi.mul_apply,seqRepl,seqTay, ← Track.length_scaleI]
    exact W.laws.repl_tay (Track.scaleI_le _ _ _ h) (Track.scaleI_good _ _ _ hc)
  tay_repl h hc := by
    funext n
    simp only [Pi.mul_apply,seqRepl,seqTay, ← Track.length_scaleI]
    exact W.laws.tay_repl (Track.scaleI_le _ _ _ h) (Track.scaleI_good _ _ _ hc)
  repl_flip {u _ _} h hc := by
    funext n
    simp only [seqRepl]
    rw [← W.laws.repl_flip (Track.scaleI_le (Track.mk b u) p n h) (hc n), ← Track.scaleI_flip]
    rfl
  repl_comm h _ _ _ _ := by
    unfold Commute SemiconjBy
    funext n
    simp only [Pi.mul_apply,seqRepl]
    exact (W.laws.repl_comm (Track.flag_sep _ _ _ h) _ _ _ _).eq


/-- Console for a secondary track, with sequence centers. -/
def pad (t : Track) : Console (ℕ → Cp p) (End W.room) t.ori :=
  ⟨_, _, Stereo.unpack_laws ((W.seqLaws t.fresh).map amp.through) t.ori.marker, by simp, t.ori.rev⟩

lemma pad_P (t I) : (W.pad t).P I =
    amp.through (fun n => (W.key (t.atN p n)).P (t.scaleI p n I)) := rfl

lemma pad_rewrite (t c I) : (W.pad t).rewrite c I =
    amp.through (fun n => (W.key (t.atN p n)).rewrite (c n) (t.scaleI p n I)) := rfl

lemma pad_tay (t c d) : (W.pad t).tay c d =
    amp.through (fun n => (W.key (t.atN p n)).tay (c n) (t.scale p n * d)) :=
  congrArg amp.through (funext (W.seqTay t.fresh t.ori c d))

lemma pad_P_orig (u I) :
    (W.pad (orig u)).P I = amp.const W.V ((W.key u).P I) := by
  simp only [pad_P, orig_atN, Track.scaleI_orig]; rfl
lemma pad_rewrite_orig (u c I) :
    (W.pad (orig u)).rewrite (fun _ => c) I = amp.const W.V ((W.key u).rewrite c I) := by
  simp only [pad_rewrite, orig_atN, Track.scaleI_orig]; rfl

lemma pad_band (t I) : (W.pad t).band I =
    amp.cut (fun n => (W.key (t.atN p n)).band (t.scaleI p n I)) :=
  (amp.cut_image _).symm

lemma pad_deg (t d) : (W.pad t).deg d =
    amp.cut (fun n => (W.key (t.atN p n)).deg (t.scale p n * d)) := by
  simp only [Console.deg,Pitch.head_coe,pad_band,Track.scaleI_head]


lemma pad_van (t c d) : (W.pad t).van c d =
    amp.cut (fun n => (W.key (t.atN p n)).van (c n) (t.scale p n * d)) := by
  rw [Console.van,pad_tay]
  exact (amp.cut_kernel _).symm

lemma pad_sized (t) : (W.pad t).Sized := by
  intro I hI
  rw [amp.len_obj,pad_band]
  refine amp.size_eq _ (tendsto_const_nhds.congr fun n => ?_)
  rw [W.key_sized _ (t.scaleI_le _ _ hI), Pitch.aperture_coe, Pitch.aperture_coe,
    t.aperture, t.length_scaleI, mul_div_mul_left _ _ (t.scale_pos p n).ne']

lemma pad_separate {s t : Track} (h : s.key ≠ t.key) {a}
    (ha : a ∈ (W.pad s).ring) : (W.pad t).Central a := by
  refine (W.pad t).central_of fun c I => ?_
  suffices (W.pad s).Central ((W.pad t).rewrite c I) from (this _ ha).symm
  refine (W.pad s).central_of fun d J => amp.through_comm ?_
  filter_upwards [Track.atN_sep p h.symm] with n hn
  exact W.laws.repl_comm hn _ _ _ _

lemma cloud_stable {ι : Type} [Finite ι] {a : Tracks ι} (ha : a.Sep) {t : Track}
    (ht : ∀ i, t.key ≠ (a i).key) (U b) :
    (W.pad t).Stable (W.cloud a U b) := by
  refine (W.pad t).stable_of (fun c I => sends_push.mpr (amp.cut_push_le ?_))
  have h : ∀ᶠ n in atTop, ∀ i, (t.atN p n).marker ≠ (a.atN p n i).marker :=
    eventually_all.mpr fun i => Track.atN_sep p (ht i)
  filter_upwards [ha.has p,h] with n hn ht using W.repl_tube hn _ _ ht _ _


lemma pad_crt {ι : Type} [Fintype ι] (t : Track) (c : ι → ℕ → Cp p) (d : ι → ℝ)
    (hc : ∀ i n, ‖c i n‖ ≤ 1) (hs : Pairwise fun i j => ∀ n, ‖c i n - c j n‖ = 1)
    (hd : ∀ i, 0 ≤ d i) (hA : ∑ i, d i ≤ t.A)
    {x : FM.El W.room} (hx : x ∈ (W.pad t).deg (∑ i, d i))
    (hv : ∀ i, x ∈ (W.pad t).van (c i) (d i)) :
    x = 0 := by
  have he : (W.pad t).deg (∑ i, d i) ⊓ ⨅ i, (W.pad t).van (c i) (d i) = ⊥ := by
    simp only [pad_deg,pad_van]
    rw [← amp.cut_iInf, ← amp.cut_inf, ← amp.cut_bot]
    refine amp.cut_congr (Eventually.of_forall fun n => bot_unique ?_)
    refine FM.le_iff.mpr fun {y} hy => ?_
    simp only [Finset.mul_sum,FM.mem_inf] at hy
    rw [FM.mem_bot]
    exact W.crt (t.atN p n) (fun i => c i n) _ (fun i => hc i n) (fun _ _ h => hs h n)
      (fun i => mul_nonneg (t.scale_pos p n).le (hd i))
      (by rw [← Finset.mul_sum, t.aperture]; gcongr; exact (t.scale_pos p n).le)
      y hy.1 (fun i => FM.mem_of_le (iInf_le _ i) hy.2)
  rw [← FM.mem_bot, ← he,FM.mem_inf, ← Finset.inf_univ_eq_iInf, FM.mem_finset_inf]
  exact ⟨hx, fun i _ => hv i⟩

end Window
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
