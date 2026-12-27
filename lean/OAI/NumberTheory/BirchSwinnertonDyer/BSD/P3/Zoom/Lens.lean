module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

@[expose] public section

noncomputable section

/-!
Rescaled filtration on transfer.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Zoom

open Probe Probe.RAb Vol

variable {P : Probe.{0}} {L : P.RAb}

lemma Scale.cast_pos (a : Scale) (i) : (0 : ℝ) < a i := by exact_mod_cast a.pos i

lemma constant_nat (n : ℕ) :
    transferMap (fun _ => n • 𝟙 L) = n • 𝟙 (Star L) := by
  unfold transferMap
  induction n with
  | zero => simp
  | succ n h => simp [add_smul,h]

def stretch (L : P.RAb) (a : Scale) : Star L ⟶ Star L :=
  transferMap (fun i => a i • 𝟙 L)

namespace Net

variable (N : Net L) (a : Scale)

def zoom : Net (Star L) where
  cut r := transfer fun i => N.cut (r * a i)
  mono _ _ h := Part.star_mono fun i =>
    N.mono (mul_le_mul_of_nonneg_right h (a.cast_pos i).le)
  zero := by simp [transfer,N.zero]
  neg r := by simp [transfer,← Part.star_neg,N.neg]
  add h k := by
    unfold transfer
    rw [← Part.star_add]
    refine Part.star_mono fun i => ?_
    rw [add_mul]
    exact N.add (mul_nonneg h (a.cast_pos i).le) (mul_nonneg k (a.cast_pos i).le)

lemma cut_zoom (r) : (N.zoom a).cut r = transfer fun i => N.cut (r*a i) := rfl

lemma cut_one (r) : (N.zoom 1).cut r = transfer fun _ => N.cut r := by simp [cut_zoom]

variable {N} {r : ℝ}

lemma Homog.zoom (h : Homog N) : Homog (N.zoom a) := by
  intro n hn r hr
  rw [← constant_nat,cut_zoom,cut_zoom,transferMap,transfer,← Part.star_preimage]
  congr 1
  funext i
  rw [mul_right_comm,h n hn (mul_pos hr (a.cast_pos i))]

variable (N)

lemma cut_image_nsmul (hr : 0 ≤ r) (n : ℕ) :
    (N.cut r).image (n • 𝟙 L) ≤ N.cut (r*n) := by
  rw [Part.image_le_iff_le_preimage]
  intro U x hx
  rw [Part.preimage_apply]
  induction n with
  | zero => simp [N.zero]
  | succ n ih =>
    rw [add_smul,one_smul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact N.add (mul_nonneg hr (by positivity)) hr (Part.mem_add ih hx)

lemma sends_stretch : Sends (N.zoom 1) (N.zoom a) (stretch L a) := by
  intro r hr
  rw [cut_one,cut_zoom,stretch,transferMap]
  unfold transfer
  rw [← Part.star_preimage]
  exact Part.star_mono fun i => Part.image_le_iff_le_preimage.mp (N.cut_image_nsmul hr.le _)

def inflate : (N.zoom 1).D ⟶ (N.zoom a).D := (N.sends_stretch a).dMap

def iota : (N.zoom 1).D ⟶ (N.zoom a).X := N.inflate a ≫ (N.zoom a).π

@[reassoc] lemma inflate_inc :
    N.inflate a ≫ (N.zoom a).inc = (N.zoom 1).inc ≫ stretch L a :=
  (N.sends_stretch a).left

variable {N}

lemma Homog.pre_stretch (h : Homog N) (hr : 0 < r) :
    ((N.zoom a).cut r).preimage (stretch L a) = (N.zoom 1).cut r := by
  rw [cut_zoom,stretch,transferMap,transfer,← Part.star_preimage,cut_one]
  congr 1
  funext i
  exact h _ (a.pos i) hr

lemma Homog.pre_inflate (h : Homog N) (hr : 0 < r) :
    ((N.zoom a).slice r).preimage (N.inflate a) = (N.zoom 1).slice r := by
  rw [slice,slice,← Part.preimage_comp,N.inflate_inc,Part.preimage_comp,h.pre_stretch a hr]

lemma Homog.pre_iota (h : Homog N) (hr : 0 ≤ r) :
    ((N.zoom a).balls.ball r).preimage (N.iota a) = ⨅ s, ⨅ _ : r < s, (N.zoom 1).slice s := by
  rw [iota,Part.preimage_comp,pre _ hr]
  simp_rw [Part.preimage_iInf]
  exact iInf_congr fun _ => iInf_congr fun hs => h.pre_inflate a (hr.trans_lt hs)

namespace Sends

variable {K : P.RAb} {M : Net K} {f : L ⟶ K}

lemma zoom (k : Sends N M f) :
    Sends (N.zoom a) (M.zoom a) (transferMap fun _ => f) := by
  intro r hr
  rw [cut_zoom,cut_zoom]
  unfold transfer transferMap
  rw [← Part.star_preimage]
  exact Part.star_mono fun i => k _ (mul_pos hr (a.cast_pos i))

@[reassoc] lemma inflate (k : Sends N M f) :
    N.inflate a ≫ (k.zoom a).dMap = (k.zoom 1).dMap ≫ M.inflate a := by
  rw [← cancel_mono (M.zoom a).inc,Category.assoc,Category.assoc,Sends.left,
    inflate_inc_assoc,inflate_inc,Sends.left_assoc]
  congr 1
  unfold stretch transferMap
  rw [← starMap_comp,← starMap_comp]
  congr 1
  funext i
  simp

@[reassoc] lemma iota (k : Sends N M f) :
    N.iota a ≫ (k.zoom a).xMap = (k.zoom 1).dMap ≫ M.iota a := by
  unfold Net.iota
  rw [Category.assoc,Sends.right,k.inflate_assoc]

end Sends

variable {U : P.up.C}

lemma glide (A : ℕ → ℕ → L.Part) (y : ℕ → Star L U)
    (h : ∀ m n : ℕ, n ≤ m → transfer (A n) (y m - y n)) :
    Loc (fun {V} (f : V ⟶ U) => ∃ z : Star L V, ∀ n, transfer (A n) (z - (Star L).res f (y n))) := by
  refine (Loc.all fun n => loc_pack (y n)).bind ?_
  intro V f hf
  choose z e using hf
  have k (m) (n : Set.Iic m) := (Part.star_pack (A n) (fun i => z m i - z n i)).mp (by
    rw [pack_sub,e,e,← PreAb.res_sub]
    exact (transfer (A n)).res _ (h m n n.2))
  refine (Loc.all fun m => Loc.all (k m)).mono ?_
  intro T g hg
  obtain ⟨d,hd,h⟩ := Up.diagonal cofinal _ (fun m => eventually_all.mpr (hg m))
  refine ⟨pack _ T (fun i => L.res (Up.run g i) (z (d i) i)), fun n => ?_⟩
  rw [(Star L).res_comp,← e,res_pack,← pack_sub]
  refine Part.mem_star ((h.and (hd.eventually (eventually_ge_atTop n))).mono fun i hi => ?_)
  simpa using hi.1 ⟨n,hi.2⟩

variable (N)

lemma complete : (N.zoom a).balls.Complete := by
  let M := N.zoom a
  apply Balls.complete_of_loc
  intro U x r hr sm hx
  obtain ⟨b,-,hb,b_lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let t n := ∑' k, r (n+k)
  have ts : Tendsto t atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add r
  refine (Loc.all fun n => (epi_iff M.π).mp inferInstance (x n)).bind ?_
  intro V f hf
  choose y e using hf
  have hy (m n) (hn : n ≤ m) : M.cut (t n + b n) (M.inc (y m) - M.inc (y n)) := by
    rw [← M.inc.app_sub]
    apply M.pre_le (tsum_nonneg fun _ => hr _) (lt_add_of_pos_right (t n) (hb n))
    rw [Part.preimage_apply,M.π.app_sub,e,e,← PreAb.res_sub]
    apply Part.res
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have ht : Summable (fun i => r (n+i)) := by
      simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr sm
    exact M.balls.ball_mono (ht.sum_le_tsum _ fun _ _ => hr _) (M.balls.step_bound hr hx n k)
  refine (glide (fun n i => N.cut ((t n+b n)*a i)) _ hy).mono ?_
  rintro T g ⟨z,hz⟩
  simp only [M.inc.natural] at hz
  obtain ⟨w,rfl⟩ := (M.hull.part_apply z).mp (by
    simpa [inc] using M.hull.isGroup_part.add ((M.cut_le _) (hz 0))
      (M.hull.arrow_part (M.D.res g (y 0))))
  refine ⟨M.π w,fun ε hε => ?_⟩
  filter_upwards [(ts.add b_lim).eventually (gt_mem_nhds (by simpa : 0+0 < ε))] with n hn
  rw [M.X.res_comp,← e,M.π.natural,← M.π.app_sub]
  apply M.balls.ball_mono hn.le
  apply M.le_pre
  rw [slice,Part.preimage_apply,M.inc.app_sub]
  exact hz _

@[instance_reducible]
def gauge : Gauge (N.zoom a).X := ⟨_, N.complete a⟩

/-- Relative bound with an infinitesimal allowance. -/
def tight (r : ℝ) : (Star L).Part := ⨅ s, ⨅ _ : r < s, (N.zoom a).cut s

lemma tight_zoom (hr : 0 ≤ r) :
    let M := N.zoom a
    N.tight a r = ((M.balls.ball r).preimage M.π).image M.inc := by
  let M := N.zoom a
  have eq : (M.balls.ball r).preimage M.π = (N.tight a r).preimage M.inc := by
    simp [M.pre hr,tight,slice,Part.preimage_iInf,M]
  change _ = ((M.balls.ball r).preimage M.π).image M.inc
  rw [eq,Part.image_preimage]
  exact (inf_of_le_right ((iInf₂_le (r+1) (lt_add_one r)).trans (M.cut_le _))).symm

lemma tight_diagonal (r) :
    N.tight a r = ⨆ t : ℕ → ℝ, ⨆ _ : Tendsto t F (𝓝 r), transfer fun i => N.cut (t i*a i) := by
  apply le_antisymm
  · obtain ⟨b,-,hb,lim⟩ := exists_seq_strictAnti_tendsto r
    refine Part.pack_le ?_
    intro U x hx
    apply Part.of_loc
    simp_rw [tight,Part.iInf_apply,cut_zoom,transfer,Part.star_pack] at hx
    refine (Loc.all fun n => hx _ (hb n)).mono ?_
    intro V f hf
    obtain ⟨d,hd,h⟩ := Up.diagonal cofinal _ hf
    rw [res_pack]
    exact Part.mem_iSup (b ∘ d) (Part.mem_iSup (lim.comp hd) (Part.mem_star h))
  exact iSup_le fun t => iSup_le fun ht => le_iInf₂ fun s hs =>
    Part.star_mono_eventually ((ht.eventually (gt_mem_nhds hs)).mono fun i hi =>
      N.mono (mul_le_mul_of_nonneg_right hi.le (a.cast_pos i).le))
end Net
end BSD.P3.Zoom

end OAI.NumberTheory.BirchSwinnertonDyer
