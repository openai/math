module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pasture
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WidePeels
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# Universal shifts and the local output
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression Filter Topology

variable {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}

structure Twine (ι : Type) where
  A : Lab finiteKit
  s : A → GG ι

structure Bow (ι : Type) where
  u : Twine ι
  v : Twine ι

variable {M : Lab finiteKit} {m : Msg ι Unit M}

namespace Twine

instance : Zero (Twine ι) := ⟨⟨finiteKit.unit,0⟩⟩

def front (v : Twine ι) (m : Msg ι Unit M) := m.pad v.A v.s

/-- Large enough to peel any shift of size at most S (ε strain),
with some finite bound R for the remainder, shared across such shifts. -/
def Broad (u : Twine ι) (σ : V ι) (S ε R : ℝ) : Prop :=
  ∀ t : Twine ι, (∀ i, ‖(t.s i).1‖ ≤ S) →
    ∃ (r : Twine ι) (p : Piece (t.A.prod r.A) u.A),
      (∀ i, ‖(r.s i).1‖ ≤ R) ∧
      NearStrain σ (X := t.A.prod r.A) (fun i => u.s (p i)) (fun i => t.s i.1 + r.s i.2) ε

end Twine

namespace Bow

instance : Zero (Bow ι) := ⟨⟨0,0⟩⟩

variable (j : Bow ι)

abbrev braid (M : Lab finiteKit) : Braid := ⟨M,j.u.A,j.v.A⟩

def msg (m : Msg ι Unit M) : Msg ι Unit (j.braid M).Y :=
  m.pad _ (fun i => j.u.s i.1 + j.v.s i.2)

omit [Fintype ι] in
lemma valid (hm : m.Valid) : (j.msg m).Valid :=
  pad_valid hm _

abbrev live (d : Dial ι H) (m : Msg ι Unit M) := d.YA (j.braid M) (j.msg m)

/-- Any choices of heads are nearly interchangeable with these tails. -/
def Cozy (m : Msg ι Unit M) (R : ℝ) (v : ℝ → Twine ι) : Prop :=
  ∀ {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}, d.Good w → d.Dawn R →
    ∀ ξ η : ℝ, 0 < ξ → 0 < η →
      ∀ u u', dist ((mk u (v ξ)).live d m) ((mk u' (v η)).live d m) ≤
        (ξ + η) * d.scale w

end Bow

section
variable [BraidAPI] [RealAPI]

omit [Fintype ι] [RealAPI] in
lemma Dial.Good.probe (g : d.Good w) (b : Braid) :
    IsProbe H d.t b.Y (b.read H d.t) :=
  BraidAPI.probe H w g.geo d.t g.nt b

lemma Dial.Good.localLaw (g : d.Good w) {b : Braid}
    {m : Msg ι Unit b.Y} (hm : m.Valid) :
    RealLaws realC w m d.J d.t d.x (b.read H d.t) :=
  RealAPI.laws.2 (g.ok hm) (g.probe b)

namespace Braid

/-- An aux-only padding. -/
def side {M U V U' V' : Lab finiteKit} (u : Piece U U') (v : Piece V V') :
    Part ⟨M,U,V⟩ ⟨M,U',V'⟩ :=
  ⟨.all _,u,v⟩

omit [RealAPI] in
lemma fixed (g : d.Good w)
    {M U V U' V' : Lab finiteKit} (u : Piece U U') (v : Piece V V')
    {m : Msg ι Unit (M.prod (U'.prod V'))} (hm : m.Valid) :
    d.YA ⟨M,U,V⟩ (m.pull (side u v).y) = d.YA ⟨M,U',V'⟩ m := by
  apply push_injective (Gate.prodUnit M).symm
  conv_rhs => rw [push_prodUnit_symm]
  exact BraidAPI.stretch g (side u v) hm

end Braid

namespace Bow

variable (j : Bow ι)

omit [RealAPI] in
lemma activated (g : d.Good w) (hm : m.Valid)
    {R e h : ℝ} (net : d.Dawn R) (he : 0 ≤ e) (pe : m.Peels R e h)
    {δ : ℝ} (hd : 0 ≤ δ) (c : cost m d.J d.t d.x ≤ δ * d.t * w) :
    dist (j.live d m) (compress m d.J d.t d.x) ≤
      (20 * pairFactor M δ + 2 * tug ι e) * d.scale w := by
  let p := Piece.fst M (j.u.A.prod j.v.A)
  have hp : (j.braid M).Early p := .inr ⟨.refl _,fun _ => rfl⟩
  rw [add_comm, add_mul]
  apply (dist_triangle _ (d.YA (j.braid M) (m.pull p)) _).trans
  apply add_le_add
  · let f (i : p.rest) := j.u.s i.1 + j.v.s i.2
    unfold live
    rw [show j.msg m = sew p m f by
      cases m with | mk σ s a => cases s <;> rfl]
    exact BraidAPI.peel g net hp hm he pe f
  · have k := Braid.fixed g (.empty j.u.A) (.empty j.v.A) (pull_valid hm (.fst ..))
    rw [pull_pull] at k
    rw [show d.YA (j.braid M) (m.pull p) = d.YA (.solo M) (m.pull Prod.fst) from k]
    exact BraidAPI.solo g hm hd c

def bulk (m : Msg ι Unit M) : ℝ :=
  (FinLaw.unif M).expect (fun i => strain m.σ 0 (m.m i))

lemma bounded (g : d.Good w) (hm : m.Valid) :
    dist (j.live d m) 0 ≤ (realC + tug ι (bulk m)) * d.scale w := by
  let o : Msg ι Unit finiteKit.unit := ⟨m.σ,none,0⟩
  let b := j.braid M
  let b' := j.braid finiteKit.unit
  let p : Braid.Part b b' := ⟨.empty _, .all _, .all _⟩
  let z := (j.msg o).pull p.y
  have oz : d.YA b z = 0 := by
    apply push_injective p.m.coord
    unfold z
    have h : o.Valid := ⟨hm.pos, by rintro _ ⟨⟩⟩
    have e : d.YA b' (j.msg o) = 0 :=
      @Subsingleton.elim (State H finiteKit.unit) _ _ _
    rw [push_zero,BraidAPI.stretch g p (j.valid h),e,zero_tens_zero]
  let v := {j.msg m with smooth := none}
  have hv : v.Valid := ⟨hm.pos, by rintro _ ⟨⟩⟩
  have k : Mend v z (bulk m) := by
    refine ⟨rfl,rfl,?_⟩
    have h : NearStrain m.σ m.m 0 (bulk m) := le_rfl
    simpa only [add_zero] using! ((h.pick (.fst M (j.u.A.prod j.v.A))).plus
      (NearStrain.refl _ (fun i => j.u.s i.2.1 + j.v.s i.2.2)))
  rw [←oz, add_mul]
  apply (dist_triangle _ (d.YA b v) _).trans
  refine add_le_add ?_ (g.mend (g.probe b) hv k)
  rw [Dial.scale, ← mul_assoc]
  exact (g.localLaw (j.valid hm)).unsmooth

abbrev tail (v : Twine ι) := mk 0 v

omit [RealAPI] in
lemma to_tail (g : d.Good w) (hm : m.Valid)
    {R e h} (net : d.Dawn R) (he : 0 ≤ e) (pe : (j.v.front m).Peels R e h) :
    dist (j.live d m) ((tail j.v).live d m) ≤ 2 * tug ι e * d.scale w := by
  let p : Piece (j.braid M).Y (M.prod j.v.A) :=
    ⟨j.u.A,((Gate.refl M).prod (.swap ..)).trans (Gate.assoc ..).symm⟩
  have hp : (j.braid M).Early p := .inl ⟨.refl _,fun _ => rfl⟩
  let y := j.v.front m
  let i := tail j.v
  let z := @Braid.side M _ _ _ _ (.empty j.u.A) (.all j.v.A)
  have k : (i.msg m).pull z.y = y.pull p := by
    refine Msg.ext rfl ?_ (funext fun a => ?_)
    · cases m with | mk σ s _ => cases s <;> rfl
    · change m.m a.1 + (0 + j.v.s a.2.2) = m.m a.1 + j.v.s a.2.2
      rw [zero_add]
  have s : sew p y j.u.s = j.msg m := by
    refine Msg.ext rfl ?_ (funext fun a => ?_)
    · cases m with | mk σ s _ => cases s <;> rfl
    · change m.m a.1 + j.v.s a.2.2 + j.u.s a.2.1 = m.m a.1 + _
      rw [add_assoc,add_comm (j.v.s _)]
  have h' : d.YA (j.braid M) (y.pull p) = (tail j.v).live d m := by
    rw [← k]
    exact Braid.fixed g (.empty _) (.all _) (i.valid hm)
  rw [← h',live,← s]
  exact BraidAPI.peel g net hp (pad_valid hm _) he pe _

lemma bridge_tail (g : d.Good w) (hm : m.Valid) {v v' : Twine ι} {e}
    {A : Lab finiteKit} (p : Piece A v.A) (q : Piece A v'.A)
    (h : NearStrain m.σ (v.s ∘ p) (v'.s ∘ q) e) :
    dist ((tail v).live d m) ((tail v').live d m) ≤ tug ι e * d.scale w := by
  let a : Piece finiteKit.unit finiteKit.unit := .all _
  let b : Braid := ⟨M,finiteKit.unit,A⟩
  let x := (tail v).msg m
  let y := (tail v').msg m
  have k : Mend (x.pull (Braid.side a p).y) (y.pull (Braid.side a q).y) e := by
    refine ⟨rfl,?_,?_⟩
    · cases m with | mk σ s _ => cases s <;> rfl
    · let r : Piece b.Y A := (.comp (.snd ..) (.snd ..))
      simpa only [zero_add] using! ((NearStrain.refl _ (fun i => m.m i.1)).plus
        ((NearStrain.refl _ (fun _ => (0 : Twine ι).s ())).plus (h.pick r)))
  have k₁ := Braid.fixed g a p ((tail v).valid hm)
  have k₂ := Braid.fixed g a q ((tail v').valid hm)
  unfold live
  erw [← k₁, ← k₂]
  exact g.mend (g.probe b) (pull_valid ((tail v).valid hm) _) k

end Bow

omit [BraidAPI] [Fintype ι] in
lemma tug_mono {e e' : ℝ} (h : 0 ≤ e) (k : e ≤ e') : tug ι e ≤ tug ι e' := by
  unfold tug
  have := one_le_realC
  have rc : 0 ≤ realC := by linarith
  have dc : 0 ≤ dimCost ι := by unfold dimCost; positivity
  gcongr

end

lemma exists_small_tug (ι : Type) {η : ℝ} (hη : 0 < η) :
    ∃ e > 0, tug ι e < η := by
  have ct : Continuous (tug ι) := by unfold tug; fun_prop (disch := positivity)
  have z : tug ι 0 < η := by simpa [tug] using hη
  have v : ∀ᶠ e in 𝓝[>] 0, (0:ℝ) < e := self_mem_nhdsWithin
  exact (v.and ((ct.continuousAt.eventually (gt_mem_nhds z)).filter_mono
      nhdsWithin_le_nhds)).exists

lemma exists_floor (m : Msg ι Unit M) (hm : m.Valid) : ∃ s > 0, ∀ i, s ≤ m.σ i := by
  have k : ∀ᶠ s in 𝓝[>] 0, ∀ i, s ≤ m.σ i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hm.pos i))
  exact ((show ∀ᶠ s in 𝓝[>] 0, (0:ℝ) < s from self_mem_nhdsWithin).and k).exists

namespace Twine

variable {W : Width ι} {s U a a' R : ℝ} {σ : V ι} {v v' : Twine ι}

def Sample (W : Width ι) (U : ℝ) (v : Twine ι) := WideSample W U (fun i => (v.s i).1)

open Real (exp)

lemma choose_L (U s : ℝ) {e} (he : 0 < e) :
    ∃ L : ℝ, 1 ≤ L ∧ s⁻¹ * (U * (exp (-L) + exp (-L))) ≤ e := by
  have t := Real.tendsto_exp_neg_atTop_nhds_zero
  exact ((eventually_ge_atTop 1).and ((((t.add t).const_mul U).const_mul (s⁻¹)).eventually
    (ge_mem_nhds (by simpa using he)))).exists

lemma exists_sample (W : Width ι) (hU : 0 < U) {L : ℝ} (hL : 1 ≤ L) :
    ∃ v, Sample W U v (exp (-L)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (W.C * L))
  have : NeZero n := ⟨(show 0 < n by exact_mod_cast (Real.exp_pos _).trans hn).ne'⟩
  obtain ⟨u,k,_⟩ := W.exists_sample W.base (Fin n) hL (by simpa using hn.le)
  refine ⟨⟨Lab.ofFinite (Fin n),fun i => (U • u i,0)⟩, ?_⟩
  change W.Fine (fun i => U⁻¹ • (U • u i)) _
  simpa [smul_smul,hU.ne'] using k

open scoped BigOperators
open FinLaw

lemma of_scaled_err (hσ : ∀ i, s ≤ σ i) (hs : 0 < s)
    {X : Type} [Fintype X] [Nonempty X] {f g : X → GG ι}
    (err : (𝔼 i, ‖(f i).1 - (g i).1‖) ≤ a) :
    NearStrain σ f g (s⁻¹ * a) := by
  apply NearStrain.symm
  rw [NearStrain, expect_unif, inv_mul_eq_div,Nat.card_eq_fintype_card,← Finset.card_univ,
    ← Finset.expect_eq_sum_div_card]
  apply le_trans _ (mul_le_mul_of_nonneg_left err (by positivity))
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun _ _ => scaled_le_inv_mul_norm hs hσ _

lemma Sample.broad (hv : Sample W U v a) (hU : 0 < U) (hσ : ∀ i, s ≤ σ i) (hs : 0 < s)
    (hR : R ≤ U / W.C) {L} (hL : 1 ≤ L) {e}
    (he : s⁻¹ * (U * (a + exp (-L))) ≤ e) :
    v.Broad σ R e (U * (W.C * L^2)) := by
  intro t h
  let := Fintype.ofFinite t.A
  obtain ⟨P,Q,_,p,r,err,b,_⟩ := WideSample.peel hv hU hL (fun i => (t.s i).1)
    (fun i => (h i).trans hR)
  refine ⟨⟨Q,fun i => (r i,0)⟩, ⟨P,⟨p,trivial⟩⟩, b, .mono ?_ he⟩
  change NearStrain σ (X := t.A × Q) (fun i => v.s (p i).1) (fun i => t.s i.1 + (r i.2,0)) _
  apply of_scaled_err hσ hs
  exact err

lemma Sample.peels (hv : Sample W U v a) (hU : 0 < U) (hσ : ∀ i, s ≤ m.σ i) (hs : 0 < s)
    (hR : R ≤ U / W.C) {L} (hL : 1 ≤ L) {e}
    (he : s⁻¹ * (U * (a + exp (-L))) ≤ e) :
    ∃ h, (v.front m).Peels R e h := by
  let i : (v.A × Unit × M) ≃ (M × v.A) := (Equiv.prodCongr (Equiv.refl v.A) (Equiv.punitProd M)).trans
    (Equiv.prodComm _ _)
  refine ⟨_, Msg.Peels.mono (Msg.peels_of_fine (v.front m) W hU hL hs hσ i (fun j => (v.s j).1) m.m hv ?_ ?_)
    hR he le_rfl⟩
  · intro x _ y
    exact add_comm (m.m y) (v.s x)
  · intro s h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact fun _ _ _ _ _ => rfl

lemma Sample.near (hv : Sample W U v a) (hv' : Sample W U v' a') (hU : 0 < U)
    (hσ : ∀ i, s ≤ σ i) (hs : 0 < s) :
    ∃ (A : Lab finiteKit) (p : Piece A v.A) (q : Piece A v'.A),
      NearStrain σ (v.s ∘ p) (v'.s ∘ q) (s⁻¹ * (U * (a+a'))) := by
  let := Fintype.ofFinite (v.A × v'.A)
  let := Fintype.ofFinite (v'.A × v.A)
  obtain ⟨e,he⟩ := W.perm (W.pad hv v'.A) (W.pad hv' v.A)
    (Nat.card_congr (Equiv.prodComm ..))
  refine ⟨v.A.prod v'.A,.fst ..,⟨_,⟨e,trivial⟩⟩,?_⟩
  change NearStrain σ (X := v.A × v'.A) (fun i => v.s i.1) (fun i => v'.s (e i).1) _
  apply of_scaled_err hσ hs
  apply le_trans _ (mul_le_mul_of_nonneg_left he hU.le)
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro i _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ hU.ne']

lemma wide (W : Width ι) (R : ℝ) : ∃ U > 0, R ≤ U / W.C := by
  refine ⟨max 1 R * W.C, mul_pos (by positivity) W.C_pos,?_⟩
  rw [mul_div_cancel_right₀ _ W.C_pos.ne']
  exact le_max_right ..

lemma exists_broad (W : Width ι) (hm : m.Valid) (S : ℝ) {ε} (he : 0 < ε) :
    ∃ v : Twine ι, ∃ R ≥ 0, v.Broad m.σ S ε R := by
  obtain ⟨U,hU,h⟩ := wide W S
  obtain ⟨s,hs,hσ⟩ := exists_floor m hm
  obtain ⟨L,hL,e⟩ := choose_L U s he
  obtain ⟨v,k⟩ := exists_sample W hU hL
  have := W.C_pos
  exact ⟨v,U * (W.C * L^2),by positivity,k.broad hU hσ hs h hL e⟩

omit [Fintype ι] in
lemma choose_for_cost [RealAPI] (hU : 0 < U) (hs : 0 < s) (ξ : ℝ) :
    ∃ L, 1 ≤ L ∧ (0 < ξ → tug ι (s⁻¹ * (U * (exp (-L) + exp (-L)))) ≤ ξ) := by
  by_cases hx : 0 < ξ
  · obtain ⟨e,he,k⟩ := exists_small_tug ι hx
    obtain ⟨L,hL,v⟩ := choose_L U s he
    exact ⟨L,hL,fun _ => (tug_mono (by positivity) v).trans k.le⟩
  · exact ⟨1,le_rfl,fun k => (hx k).elim⟩

end Twine

open Real (exp)
open Twine

variable [BraidAPI] [RealAPI]

lemma Bow.exists_cozy (W : Width ι) (hm : m.Valid) (R : ℝ) :
    ∃ v, Cozy m R v := by
  obtain ⟨U,hU,h⟩ := wide W R
  obtain ⟨s,hs,hσ⟩ := exists_floor m hm
  choose L hL e using fun ξ => choose_for_cost (ι := ι) hU hs (ξ/4)
  choose v hv using fun ξ => exists_sample W hU (hL ξ)
  refine ⟨v,?_⟩
  intro H d w g n ξ η hx hy u u'
  let E ξ η := s⁻¹ * (U * (exp (-L ξ) + exp (-L η)))
  have ne ξ η : 0 ≤ E ξ η := by unfold E; positivity
  have head (u : Twine ι) {ξ : ℝ} (hx : 0 < ξ) :
      dist ((mk u (v ξ)).live d m) ((tail (v ξ)).live d m) ≤ (ξ/2) * d.scale w := by
    obtain ⟨_,pe⟩ := (hv ξ).peels (m := m) hU hσ hs h (hL ξ) le_rfl
    apply (to_tail (mk u (v ξ)) g hm n (ne ξ ξ) pe).trans
    refine mul_le_mul_of_nonneg_right ?_ g.scale
    have : tug ι (E ξ ξ) ≤ ξ / 4 := e _ (by positivity)
    linarith
  obtain ⟨A,p,q,k⟩ := (hv ξ).near (hv η) hU hσ hs
  have et : tug ι (E ξ η) ≤ (ξ + η)/2 := by
    rcases le_total (exp (-L ξ)) (exp (-L η)) with h | h
    · apply (tug_mono (ne ξ η) (show E ξ η ≤ E η η by unfold E; gcongr)).trans
      exact (e η (by positivity)).trans (by linarith)
    · apply (tug_mono (ne ξ η) (show E ξ η ≤ E ξ ξ by unfold E; gcongr)).trans
      exact (e ξ (by positivity)).trans (by linarith)
  have b := (bridge_tail g hm p q k).trans (mul_le_mul_of_nonneg_right et g.scale)
  exact (dist_triangle _ _ _).trans
    ((add_le_add (head u hx)
      ((dist_triangle _ _ _).trans (add_le_add b ((dist_comm ..).trans_le (head u' hy))))).trans
      (by apply le_of_eq; ring))

/-- A modulus for echoes changing real frames. -/
lemma Dial.dist_transport {b : Braid} {m : Msg ι Unit b.Y}
    (hm : m.Valid) {η : ℝ} (he : 0 < η) :
    ∃ δ > (0:ℝ), ∀ (L : V ι ≃ₗ[ℝ] V ι), (∀ x, ‖L x - x‖ ≤ δ * ‖x‖) →
      ∀ {H : Geo finiteKit} {w : ℝ} {d : Dial ι H} (_g : d.Good w)
        {D : ALab finiteKit} {J : Mark ι Unit D} {x : State H D.lab},
      J.Valid → Refines J (d.J.push L (.refl _)) d.t x d.x →
      dist (d.YA b m) ((Dial.mk D J d.t x).YA b m) ≤ η * d.scale w := by
  obtain ⟨s,hs,hσ⟩ := exists_floor m hm
  obtain ⟨B,hB,h⟩ : ∃ B, 0 ≤ B ∧ ∀ i, ‖(m.m i).1‖ ≤ B :=
    (Set.finite_range (fun i => ‖(m.m i).1‖)).bddAbove.imp fun z hz =>
      ⟨by simpa using show 0 ≤ z from
        (norm_nonneg _).trans (hz (Set.mem_range_self (Classical.arbitrary _))),
       fun _ => hz (Set.mem_range_self _)⟩
  let E δ := s⁻¹ * (δ * ‖m.σ‖)
  let e δ := s⁻¹ * (δ * B)
  have c : Continuous fun δ => sleeve ι (E δ) + tug ι (e δ) := by
    unfold sleeve tug E e
    fun_prop (disch := positivity)
  obtain ⟨δ,hd,hE,hη⟩ : ∃ δ > 0, E δ ≤ 1/2 ∧ sleeve ι (E δ) + tug ι (e δ) ≤ η := by
    apply Filter.Eventually.exists (f := 𝓝[>] 0)
    rw [eventually_and,eventually_and]
    have c' : Continuous E := by unfold E; fun_prop
    refine ⟨self_mem_nhdsWithin, (c'.continuousWithinAt.eventually (ge_mem_nhds ?_)),
      c.continuousWithinAt.eventually (ge_mem_nhds ?_)⟩
    · simp [E]
    · simpa [E,e,sleeve,tug] using he
  refine ⟨δ,hd,?_⟩
  intro L near H w d g D J x hj ref
  have near' : NearId m.σ L (E δ) := by
    intro y
    apply (scaled_le_inv_mul_norm hs hσ _).trans
    simp only [E,mul_assoc]
    gcongr
    exact (near y).trans (mul_le_mul_of_nonneg_left (unscale hm.pos y) hd.le)
  have me : Mend m (m.push L (.refl _)) (e δ) := by
    refine ⟨rfl,rfl,.of_forall fun i => ?_⟩
    exact (scaled_le_inv_mul_norm hs hσ _).trans (mul_le_mul_of_nonneg_left
      ((near _).trans (mul_le_mul_of_nonneg_left (h i) hd.le)) (by positivity))
  let d' := { d with J := d.J.push L (.refl _) }
  have g' : d'.Good w := ⟨g.geo,g.valid.push ..,g.caps⟩
  have check : ((Dial.mk D J d.t x).YA b m) = d'.YA b m :=
    (g'.localLaw hm).precision hj ref
  rw [check]
  apply le_trans _ (mul_le_mul_of_nonneg_right hη g.scale)
  rw [add_mul]
  apply (dist_triangle_right _ _ _).trans
  refine add_le_add ?_ (g'.mend (g'.probe b) hm me)
  rw [Dial.scale, ← mul_assoc]
  exact (g.localLaw hm).transport L _ (by unfold E; positivity) hE near'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
