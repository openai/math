module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Family
import OAI.NumberTheory.BSD.RADCOM.C08.Core.CheapProduct
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Early

/-!
# Closure of canonical families under maps and tensors

For maps, first embeddings by passage, then split projections using
lattice operations, then factor an arbitrary map this way.
-/

set_option maxHeartbeats 60000
namespace OAI.NumberTheory.BSD.RADCOM.Rotor
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Atlas

variable {W : Coh} {G : QGroup} [W.Core] {R : Rotor W G}
variable [R.Atlas] [R.Passage] [R.Audit]
variable {A B : W.C.Ob} {x y : Z G → W.G.Cut} {f : W.G.Arr}

namespace Family

omit [R.Atlas] [R.Audit] [W.Core] in
private lemma mismatch_map (vx : ∀ z, W.Visible A (x z))
    (a : W.Neutral A) (b : W.Neutral B) (i : W.Integral A B f) (m : f.Mono)
    (g : R.rotation.Germ) (z) {d : ℝ} (hd : 0 < d) :
    R.mismatch B (fun z => f.map (x z)) g z d = R.mismatch A x g z d :=
  congrArg₂ (· + ·)
    (Passage.leak_map g hd a b i m (high_seq vx z) (low_seq vx g z))
    (Passage.leak_map g hd a b i m (low_seq vx g z) (high_seq vx z))

omit [R.Atlas] [R.Audit] in
lemma map_mono (hx : R.Family A x) (i : W.Integral A B f) (m : f.Mono)
    (b : W.Neutral B) : R.Family B (fun z => f.map (x z)) :=
  ⟨b, fun z => i.visible_map (hx.visible z), f.continuous_map.comp hx.continuous,
    fun z => (hx.cheap z).map i hx.neutral b,
    hx.tiny.mono (f' := R.mismatch B _) fun g z _ hd =>
      (mismatch_map hx.visible hx.neutral b i m g z hd).le⟩

lemma comap_mono (hy : R.Family B y) (i : W.Integral A B f) (m : f.Mono)
    (a : W.Neutral A) : R.Family A (fun z => f.comap (y z)) := by
  have v := fun z => i.visible_comap (hy.visible z)
  have hm : R.Family B (fun z => f.map (f.comap (y z))) := by
    simp only [Arr.map_comap]
    exact (of_clear (i.clear_im a hy.neutral)).inf hy
  exact ⟨a, v, f.continuous_comap.comp hy.continuous,
    fun z => (hy.cheap z).comap i a hy.neutral,
    hm.tiny.mono (f' := R.mismatch A _) fun g z _ hd =>
      (mismatch_map v a hy.neutral i m g z hd).ge⟩

omit [R.Passage] [W.Core] in
private lemma comap_map (hx : R.Family A x) (i : W.Integral A B f) (b : W.Neutral B) :
    R.Family A (fun z => f.comap (f.map (x z))) := by
  rw [show (fun z => f.comap (f.map (x z))) = fun z => f.ker ⊔ x z by
    funext z
    rw [Arr.comap_map, i.on.src, inf_eq_left.mpr (hx.visible z).le]]
  exact (of_clear (i.clear_ker hx.neutral b)).sup hx

lemma map_split (hx : R.Family A x) (i : W.Integral A B f)
    {s} (j : W.Integral B A s) (m : s.Mono) (e : f ⊚ s = (W.η.ob B).id)
    (b : W.Neutral B) : R.Family B (fun z => f.map (x z)) := by
  have h := (hx.comap_map i b).comap_mono j m b
  refine (congrArg (R.Family B) (funext fun z => ?_)).mp h
  rw [← Arr.comap_comp (j.on.tgt.trans i.on.src.symm), e, Ob.comap_id,
    inf_eq_left.mpr (i.visible_map (hx.visible z)).le]

lemma comap_split (hy : R.Family B y) (i : W.Integral A B f)
    {s} (j : W.Integral B A s) (m : s.Mono) (e : f ⊚ s = (W.η.ob B).id)
    (a : W.Neutral A) : R.Family A (fun z => f.comap (y z)) := by
  have h := (hy.map_mono j m a).comap_map i hy.neutral
  refine (congrArg (R.Family A) (funext fun z => ?_)).mp h
  rw [← Arr.map_comp, e, Ob.map_id, inf_eq_left.mpr (hy.visible z).le]

lemma both (a : W.Neutral A) (b : W.Neutral B) (i : W.Integral A B f) :
    (∀ x, R.Family A x → R.Family B (fun z => f.map (x z))) ∧
    (∀ y, R.Family B y → R.Family A (fun z => f.comap (y z))) := by
  have n := a.plus b
  have L := W.integral_id a.bundle
  have P := L.pair i
  have M := Arr.Mono.of_comp ((Arr.fst_comp_pair L.on.tgt i.on.tgt).symm ▸
    (Ob.mono_id (W.η.ob A)))
  have S := W.integral_snd a.bundle b.bundle
  have I := W.integral_inr a.bundle b.bundle
  rw [← Arr.snd_comp_pair L.on.tgt i.on.tgt (L.on.src.trans i.on.src.symm)]
  simp only [Arr.map_comp, Arr.comap_comp (P.on.tgt.trans S.on.src.symm)]
  constructor
  · exact fun _ hx => (hx.map_mono P M n).map_split S I (Ob.mono_inr ..) (Ob.snd_inr ..) b
  · exact fun _ hy =>
      (hy.comap_split S I (Ob.mono_inr ..) (Ob.snd_inr ..) n).comap_mono P M a

end Family

section
omit [R.Audit]
variable (g : R.rotation.Germ) {d : ℝ} (hd : 0 < d)
variable {u v u' v' : ℝ → W.G.Cut}
include hd

omit [W.Core] [R.Passage] in
lemma leak_triangle (hu : W.VisibleSeq A u) (hv : W.VisibleSeq A v) (hu' : W.VisibleSeq A u') :
    R.leak g d A u u' ≤ R.leak g d A u v + R.leak g d A v u' := by
  rw [← gap_pin g hd hu hu', ← gap_pin g hd hu hv, ← gap_pin g hd hv hu']
  exact gap_triangle ..

lemma leak_right_le (hu : W.VisibleSeq A u) (hu' : W.VisibleSeq A u') (hv : W.VisibleSeq B v) :
    R.leak g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v) ≤ W.r B * R.leak g d A u u' := by
  rw [Passage.leak_cyl_right g hd hu hu' hv, mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (hv.ulen_nonneg _)) (leak_nonneg g hd hu hu')

public lemma leak_cyl_le (hu : W.VisibleSeq A u) (hv : W.VisibleSeq B v)
    (hu' : W.VisibleSeq A u') (hv' : W.VisibleSeq B v') :
    R.leak g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v') ≤
      W.r B * R.leak g d A u u' + W.r A * R.leak g d B v v' := by
  refine (leak_triangle g hd (hu.cyl hv) (hu'.cyl hv) (hu'.cyl hv')).trans
    (add_le_add (leak_right_le g hd hu hu' hv) ?_)
  rw [Passage.leak_cyl_left g hd hu' hv hv']
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (hu'.ulen_nonneg _)) (leak_nonneg g hd hv hv')

lemma miss_cyl_le (hu : W.VisibleSeq A u) (hv : W.VisibleSeq B v)
    (hu' : W.VisibleSeq A u') (hv' : W.VisibleSeq B v') :
    R.miss g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v') ≤
      W.r B * R.miss g d A u u' + W.r A * R.miss g d B v v' := by
  rw [miss, miss, miss, mul_add, mul_add, add_add_add_comm (W.r B * _)]
  exact add_le_add (leak_cyl_le g hd hu hv hu' hv') (leak_cyl_le g hd hu' hv' hu hv)

lemma cancel_miss (hu : W.VisibleSeq A u) (hv : W.VisibleSeq B v)
    (hu' : W.VisibleSeq A u') (hv' : W.VisibleSeq B v') :
    (W.r A - ulen g.U u) * R.miss g d B v v' ≤
      R.miss g d (A * B) (cylSeq W A B u v) (cylSeq W A B u' v') +
        W.r B * R.miss g d A u u' := by
  have h := leak_triangle g hd (hu.cyl hv) (hu'.cyl hv') (hu.cyl hv')
  have k := leak_triangle g hd (hu.cyl hv') (hu'.cyl hv') (hu.cyl hv)
  rw [Passage.leak_cyl_left g hd hu hv hv'] at h
  rw [Passage.leak_cyl_left g hd hu hv' hv] at k
  unfold miss
  linarith only [h, k, leak_right_le g hd hu hu' hv', leak_right_le g hd hu' hu hv']

end

namespace Family

omit [R.Audit] in
lemma cyl (hx : R.Family A x) (hy : R.Family B y) :
    R.Family (A * B) (fun z => W.cyl A B (x z) (y z)) := by
  refine ⟨hx.neutral.mul hy.neutral,
    fun z => ((hx.visible z).seq.cyl (hy.visible z).seq) 0,
    (hx.continuous.mul continuous_const).sup (continuous_const.mul hy.continuous),
    fun z => (hx.cheap z).cyl (hy.cheap z) hx.neutral hy.neutral,
    ((hx.tiny.scale (W.r_nonneg B)).add (hy.tiny.scale (W.r_nonneg A))).mono
      (f' := R.mismatch _ _) (fun g z _ hd =>
        miss_cyl_le g hd (high_seq hx.visible z) (high_seq hy.visible z)
          (hx.seq g z) (hy.seq g z))⟩

lemma mul (hx : R.Family A x) (hy : R.Family B y) :
    R.Family (A * B) (fun z => x z * y z) := by
  have h := (hx.cyl (of_clear hy.neutral.clear_bot)).inf
    ((of_clear hx.neutral.clear_bot).cyl hy)
  refine (congrArg (R.Family _) (funext fun z => ?_)).mp h
  rw [Pi.inf_apply, Coh.cyl_bot_right, Coh.cyl_bot_left]
  exact PureRects.exchange (hx.visible z).le (hy.visible z).le

end Family

public theorem familyBasic [R.Law] : R.action.Basic where
  neutral h := Family.neutral h
  visible h := Family.visible h
  continuous h := Family.continuous h
  cheap h := Family.cheap_early h
  length h := Family.length h
  early h := Family.early h
  closed := closed_core
  shift h := Family.shift h
  clear h := Family.of_clear h
  inf h := Family.inf h
  sup h := Family.sup h
  mul h := Family.mul h
  map hx i b := (Family.both (Family.neutral hx) b i).1 _ hx
  comap hy i a := (Family.both a (Family.neutral hy) i).2 _ hy

variable [R.Law]

omit [R.Audit] in
/-- Cancellation criterion. Continuity by generic cylinder lengths,
matching by cancelling the leak multiplier. -/
public lemma cancellation
    (a : W.Neutral A) (vx : ∀ z, W.Visible A (x z)) (cx : W.Cheap A Z.early x)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (S : W.C.Ob) (K B : W.G.Cut),
      R.action.Core S K ∧ R.action.Core (S * A) B ∧ len K < W.r S ∧
      ∀ z, dist (W.cyl S A (R.action.tr S K z) (x z)) (R.action.tr (S * A) B z)
        ≤ ε * (W.r S - len K)) :
    R.action.Orbit A x := by
  have ap {ε : ℝ} (hε : 0 < ε) : ∃ S y p m, R.Family S y ∧ R.Family (S * A) p ∧
      0 < m ∧ (∀ z, W.r S - len (y z) = m) ∧
      ∀ z, dist (W.cyl S A (y z) (x z)) (p z) ≤ ε * m := by
    obtain ⟨S,K,B,hK,hB,hl,h⟩ := approx ε hε
    exact ⟨_,_,_,_,hK.orbit,hB.orbit,sub_pos.mpr hl,
      fun z => by rw [Family.length hK.orbit z, hK.tr_one], h⟩
  refine ⟨a, vx, ?_, fun z => cx.comp ((Z.tendsto_mul_left_early z).comp Z.tendsto_tau_neg_early),
    Tiny.approx (f := R.mismatch A x) ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S,y,p,m,hy,hp,hm,em,h⟩ := ap (half_pos (half_pos hε))
    have ct : Continuous (fun w => W.cyl S A (y w) (x z)) :=
      (hy.continuous.mul continuous_const).sup continuous_const
    have l := (h z).trans_lt (mul_lt_mul_of_pos_right (half_lt_self (half_pos hε)) hm)
    filter_upwards [((ct.dist hp.continuous).tendsto z).eventually (gt_mem_nhds l)] with w hw
    change dist (W.cyl S A (y w) (x z)) (p w) < ε / 2 * m at hw
    have e : dist (W.cyl S A (y w) (x w)) (W.cyl S A (y w) (x z)) = m * dist (x w) (x z) := by
      rw [← em w]
      exact Ob.dist_cross_left (hy.visible w).le (vx w).le (vx z).le
    apply lt_of_mul_lt_mul_left _ hm.le
    rw [← e]
    apply (dist_triangle _ (p w) _).trans_lt
    rw [dist_comm (p w)]
    linarith only [h w, hw, mul_pos hε hm]
  · intro ε hε
    obtain ⟨S,y,p,m,hy,hp,hm,em,h⟩ := ap (half_pos hε)
    refine ⟨_, (hp.tiny.add (hy.tiny.scale (W.r_nonneg A))).scale (inv_nonneg.mpr hm.le),
      fun g z d hd => ?_⟩
    let q w := W.cyl S A (y w) (x w)
    have vq w : W.Visible (S * A) (q w) := ((hy.visible w).seq.cyl (vx w).seq) 0
    have l : m * R.mismatch A x g z d ≤
        R.mismatch (S * A) q g z d + W.r A * R.mismatch S y g z d := by
      rw [← em z, ← ulen_const g.U (y z)]
      exact cancel_miss g hd (high_seq hy.visible z) (high_seq vx z) (hy.seq g z) (low_seq vx g z)
    apply le_of_mul_le_mul_left _ hm
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
    linarith only [l, mismatch_le vq hp.visible h g z hd]

end OAI.NumberTheory.BSD.RADCOM.Rotor
