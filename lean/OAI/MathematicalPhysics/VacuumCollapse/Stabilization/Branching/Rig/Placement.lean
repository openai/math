module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Placement

/-!
# Reduction of placement to the multiscale construction

We prove the placement assertion from two steps inside the sequence argument.

* `Preparation`: At all depths K in a suitable interval (including finite
  and infinite K), scale the cone geometry and set up the gauge. Prepare all
  the data for the pulse construction, by formulas uniform in K.
* `Dispatch`: Given an array and such preparations (internally depending
  on K), find some K with the pulses obtained, giving the desired station
  and optical behavior.

For families we can always use a single parameter space by embedding.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.Rig.Depth Bench Filter Set
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology

structure Script where
  base : Bench
  chart : Hy (ℕ → Kit → Lift → ConePatch)

abbrev Script.bench (s : Script) [Depth] : Bench := { s.base with chart := s.chart K }

def Script.staged [Zoom] [Depth] (s : Script) (a : Hy Lot) : Prop :=
  letI := s.bench
  Brief ∧ Sweep a

def Script.finish [Zoom] [Depth] (s : Script) (a : Hy Lot) : Prop :=
  letI := s.bench
  Finish a

def Dispatch : Prop :=
  ∀ [Zoom] [Early] (J : ℕ) (s : Script) (a : Hy (ℕ → Lot)),
    (∀ [Depth] [Slow], Ev (J ≤ K) → s.staged (a K)) →
    ∃ _ : Depth, Slow ∧ Ev (J ≤ K) ∧ s.finish (a K)

structure Extras where
  n : ℕ
  p : Profile
  B : ℝ
  W : ℝ

def Extras.OK (e : Extras) : Prop :=
  0 < e.n ∧ StrongProfile e.p ∧ 1 ≤ e.B ∧ 1 ≤ e.W

structure Booking where
  v : Hall
  a : Lot
  B : ℝ
  W : ℝ

def Booking.OK (q : Booking) (I S : ℕ) : Prop :=
  1 ≤ q.B ∧ WeakRequest I S q.B q.v q.a ∧ 1 ≤ q.W

structure Levels (I : Hy ℕ) (θ : Hy ℝ) : Prop where
  huge : ¬ Std 0 I
  order : Std 1 I
  theta : Std 2 θ
  pos : Ev (0 < θ)
  tiny : θ ≺[spare] 1

structure Preparation : Prop where
  strong [Zoom] [Early] (I : Hy ℕ) (θ : Hy ℝ) (u : Hy (Basis Param)) (e : Hy Extras)
      (h : Levels I θ) (hu : Std 1 u) (hg : Ev (u.Good I S)) (he : Std 2 e) (ho : Ev e.OK) :
      ∃ s : Script, s.base.weak = false ∧ ∀ [Depth] [Slow] (a : Hy Lot),
        Ev (StrongRequest I S e.B b r θ θ u e.n e.p a) → s.staged a
  weak [Zoom] [Early] (I : Hy ℕ) (θ : Hy ℝ) (q : Hy Booking)
      (h : Levels I θ) (hq : Std 1 q) (ho : Ev (q.OK I S)) :
      ∃ s : Script, s.base.weak = true ∧ ∀ [Depth] [Slow], s.staged q.a

/-! ## Reduction -/

end
end

noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.Rig.Depth Bench Filter Set TopologicalSpace
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology

def Send (J Ph I S : ℕ) (L : ℕ → ℕ) (θ : ℝ) (u : Basis Param)
    (e : Extras) (b : ℝ) : Prop :=
  ∃ r ∈ Ioc (0:ℝ) (b^J), ∀ a : Lot,
    StrongRequest I S e.B b r θ θ u e.n e.p a → HasStrong J Ph I S L e.W b r a

def Install (J I S : ℕ) (L : ℕ → ℕ) (q : Booking) (b : ℝ) : Prop :=
  ∃ r ∈ Ioc (0:ℝ) (b^J), HasWeak J I S L q.W b r q.a

def StrongCode (J Ph I S : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ u : Basis Param, u.Good I S →
    ∃ θ > 0, ∀ e : Extras, e.OK → ∃ᶠ b in 𝓝[>] 0, Send J Ph I S L θ u e b

def WeakCode (J I S : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ q : Booking, q.OK I S → ∃ᶠ b in 𝓝[>] 0, Install J I S L q b

/-- Encode a compact family parameter in Param. -/
lemma pack {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [Nonempty X] [SecondCountableTopology X] {M : Set X} (hM : IsCompact M) :
    ∃ (f : X → Param) (g : Param → X),
      ContinuousOn f M ∧ IsCompact (f '' M) ∧ ContinuousOn g (f '' M) ∧
      MapsTo g (f '' M) M ∧ SurjOn g (f '' M) M ∧ Function.LeftInverse g f := by
  let := metrizableSpaceMetric X
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let f : X → Param := fun x i => (e x i).val
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.piMap fun _ => .subtypeVal).comp he
  let g := Function.invFun f
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun hf.injective
  refine ⟨f,g,hf.continuous.continuousOn,hM.image hf.continuous,?_,?_,?_,hg⟩
  · apply hf.continuousOn_iff.mpr
    exact continuousOn_id.congr (by rintro _ ⟨_,_,rfl⟩; exact congrArg f (hg _))
  · rintro _ ⟨x,hx,rfl⟩
    rwa [hg]
  · exact fun x hx => ⟨f x, mem_image_of_mem f hx, hg x⟩

lemma back {X : Type} (a : KitFamily X) {f : X → Param} {g : Param → X}
    (h : Function.LeftInverse g f) :
    (a.pull (f '' a.K) g).pull a.K f = a := by
  cases a
  simp only [KitFamily.pull, h _]

lemma supply {J Ph I S : ℕ} {L : ℕ → ℕ}
    (hs : StrongCode J Ph I S L) (hw : WeakCode J I S L) :
    Supply J Ph I I S L where
  strong u hu := by
    obtain ⟨f,g,_,hc,hg,hm,hj,_⟩ := pack hu.compact
    obtain ⟨θ,hθ,h⟩ := hs _ (hu.pull hc hg hm)
    refine ⟨θ,hθ,θ,hθ,fun n hn p hp B hB W hW =>
      (h ⟨n,p,B,W⟩ ⟨hn,hp,hB,hW⟩).mono fun b ⟨r,hr,send⟩ => ⟨r,hr,?_⟩⟩
    intro X _ _ _ _ a ha
    obtain ⟨k,l,hk,hc,hl,hm,_,he⟩ := pack ha.steady.compact
    rw [← back a he]
    exact (send _ ((ha.pull hc hl hm).replace hj)).pull hk (mapsTo_image k a.K)
  weak B hB v a ha W hW := by
    obtain ⟨k,l,hk,hc,hl,hm,_,he⟩ := pack ha.steady.compact
    refine (hw ⟨v,_,B,W⟩ ⟨hB,ha.pull hc hl hm,hW⟩).mono fun b ⟨r,hr,install⟩ => ⟨r,hr,?_⟩
    rw [← back a he]
    exact install.pull hk (mapsTo_image k a.K)

section Fine
open scoped SmoothBranching.Ultra.Grow

variable [Zoom] [Depth]

/-- Choose robustness order increasing slowly enough for full output regularity. -/
lemma precision [Bench] {a : Hy Lot} {G F : Hy (Param → Cyl.Fabric)}
    {H : Hy (Param → Optic.Phases)} {Ph} (h : Final Ph a G F H)
    (J : ℕ) {I : Hy ℕ} (hI : ¬ Std 0 I) (L : ℕ → ℕ) :
    ∃ j : Hy ℕ, Near atTop j ∧ Ev (j ∈ Icc J I) ∧ Ev (Result (max j (L j)) S b a G F) := by
  let P : Hy (ℕ → Prop) := fun j => j ≤ I ∧ Result (max j (L j)) S b a G F
  obtain ⟨j,hj,g⟩ := overspill P fun j => Ev.and
    ((not_std_iff.mp hI _ (.const j)).mono le_of_lt) (h.result _)
  exact ⟨j,hj,(near_atTop.mp hj J).and g.left,g.right⟩

lemma adjust {j : Hy ℕ} (hj : Near atTop j) {d : Hy Kit} {h : Hy Cyl.Fabric}
    (g : Ev (Allows j r d h)) : Adjust d h := by
  have q (n : ℕ) : h ≲g[mac,Cyl.cdGauge n] (r ^ 4) := by
    refine ⟨r^4, ?_, by ugrow []⟩
    filter_upwards [g, near_atTop.mp hj n] with _ g hj using (g.of_le hj).2
  exact ⟨g.left, Optic.cd_iff_raw.mp q |>.2 _⟩

variable (J Ph : ℕ) (L : ℕ → ℕ) {I : Hy ℕ} (hI : ¬ Std 0 I)
  {W : Hy ℝ} (hW : Std 2 W) (ho : Ev (1 ≤ W))
include hI hW ho

lemma hasStrong [Bench] {a : Hy Lot} (h : Finish a) (hs : weak = false) :
    Ev (HasStrong J Ph I S L W b r a) := by
  obtain ⟨G,F,H,g⟩ := h Ph
  obtain ⟨j,hj,jI,t⟩ := precision g J hI L
  have power : Ev (∀ t ∈ a.K, ∀ h, Allows j r (a.d t) h →
      Optic.Power J Ph W b r (a.d t) (G t + h) (F t + h) (H t)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_forall.mpr fun _ => ev_imp.mpr fun gh =>
      g.power hs ht (adjust hj gh) ho hW.level_bound J
  filter_upwards [jI,t,g.ends hs J,g.tracksEnds hs J,power] with _ ji t ends tracks pow
  exact ⟨_,ji,_,_,_,t,ends,tracks,pow⟩

lemma hasWeak [Bench] {a : Hy Lot} (h : Finish a) (hw : weak = true) :
    Ev (HasWeak J I S L W b r a) := by
  obtain ⟨G,F,H,g⟩ := h 0
  obtain ⟨j,hj,jI,t⟩ := precision g J hI L
  have tests : Ev (∀ t ∈ a.K, ∀ h, Allows j r (a.d t) h →
      WeakTests J W b r (a.d t) (G t + h) (F t + h)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_forall.mpr fun _ => ev_imp.mpr fun gh =>
      g.tests hw ht (adjust hj gh) ho hW.level_bound J
  filter_upwards [jI,t,g.masked hw,tests] with _ ji t m ts
  exact ⟨_,ji,_,_,t,m,ts⟩

end Fine

lemma width [Zoom] [Early] [Depth] {J : ℕ} (h : Ev (J ≤ K)) :
    Ev (r ∈ Ioc (0:ℝ) (b^J)) := by
  filter_upwards [r_pos,b_pos,b_lt,h] with _ p bp bl h using
    ⟨p,pow_le_pow_of_le_one bp.le bl.le h⟩

section Construction

variable (prep : Preparation) (run : Dispatch)
variable (J Ph : ℕ) (L : ℕ → ℕ) {I : Hy ℕ} {θ : Hy ℝ} (h : Levels I θ)
include prep run h

lemma install [Zoom] [Early] (q : Hy Booking) (hq : Std 1 q) (ho : Ev (q.OK I S)) :
    Ev (Install J I S L q b) := by
  obtain ⟨s,hw,k⟩ := prep.weak I θ q h hq ho
  obtain ⟨d,_,hj,g⟩ := run J s (fun _ => q.a) (fun _ => k)
  let := s.bench
  exact ev_exists.mpr ⟨r,(width hj).and (hasWeak J L h.huge ((hq.map Booking.W).mono (by decide))
    ho.right.right g hw)⟩

lemma send [Zoom] [Early] (u : Hy (Basis Param)) (e : Hy Extras)
    (hu : Std 1 u) (hg : Ev (u.Good I S)) (he : Std 2 e) (ho : Ev e.OK) :
    Ev (Send J Ph I S L θ u e b) := by
  obtain ⟨s,hs,start⟩ := prep.strong I θ u e h hu hg he ho
  by_contra bad
  let fail : Hy (ℝ → Lot → Prop) := fun r a =>
    StrongRequest I S e.B b r θ θ u e.n e.p a ∧ ¬ HasStrong J Ph I S L e.W b r a
  have choose : Ev (∃ f : ℝ → Lot, ∀ r ∈ Ioc (0:ℝ) (b ^ J), fail r (f r)) := by
    classical
    filter_upwards [ev_not.mpr bad] with _ bad
    unfold Send at bad
    push Not at bad
    choose! f hf using bad
    exact ⟨f,hf⟩
  obtain ⟨f,hf⟩ := ev_exists.mp choose
  have k [Depth] (hk : Ev (J ≤ K)) : Ev (fail r (f r)) := (width hk).mp (hf.all r)
  obtain ⟨d,_,hj,g⟩ := run J s (fun k => f (b ^ k)) (fun hk => start _ (k hk).left)
  let := s.bench
  exact ev_not.mp (k hj).right (hasStrong J Ph L h.huge (he.map Extras.W)
    ho.right.right.right g hs)

omit prep run h in
lemma often [Zoom] [Early] (p : Hy (ℝ → Prop)) (hp : Std 2 p) (g : Ev (p b)) :
    Ev (∃ᶠ x in 𝓝[>] 0, p x) := by
  have k : Ev (∀ u : ℝ, 0 < u → ∃ x ∈ Ioo 0 u, p x) := by
    apply (Std.ev_forall (k:=2) _).mpr
    · intro u hu
      apply ev_imp.mpr
      intro pos
      have lt := bsep _ (hu.map (·⁻¹))
      filter_upwards [g,pos,b_pos,lt] with _ g p bp lt using ⟨_, ⟨bp,(inv_lt_inv₀ p bp).mp lt⟩, g⟩
    · ustd [hp]
  filter_upwards [k] with _ k
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,l⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨x,hx,g⟩ := k u hu
  exact ⟨x,l hx,g⟩

lemma strongCode [Zoom] [Early] : Ev (StrongCode J Ph I S L) := by
  unfold StrongCode
  have s2 := Sstd.mono (show 1 ≤ 2 by decide)
  have i2 := h.order.mono (show 1 ≤ 2 by decide)
  apply (Std.ev_forall (k:=1) _).mpr
  · intro u hu
    apply ev_imp.mpr
    intro hg
    refine ev_exists.mpr ⟨θ,h.pos.and ?_⟩
    have u2 := hu.mono (show 1 ≤ 2 by decide)
    apply (Std.ev_forall (k:=2) _).mpr
    · intro e he
      apply ev_imp.mpr
      intro ho
      exact often _ (by ustd [i2,s2,h.theta,u2,he]) (send prep run J Ph L h u e hu hg he ho)
    · ustd [i2,s2,h.theta,u2]
  · ustd [h.order,Sstd]

lemma weakCode [Zoom] [Early] : Ev (WeakCode J I S L) := by
  unfold WeakCode
  have s2 := Sstd.mono (show 1 ≤ 2 by decide)
  have i2 := h.order.mono (show 1 ≤ 2 by decide)
  apply (Std.ev_forall (k:=1) _).mpr
  · intro q hq
    apply ev_imp.mpr
    intro ho
    exact often _ (by ustd [i2,s2,hq.mono (show 1 ≤ 2 by decide)]) (install prep run J L h q hq ho)
  · ustd [h.order,Sstd]

lemma placementOf {pitch : Hy ℝ} (sep : Huge 2 pitch⁻¹) :
    ∃ i : ℕ, ∀ s ≥ i, Supply J Ph i i s L := by
  apply ev_const.mp
  refine ev_exists.mpr ⟨I,?_⟩
  apply (Std.ev_forall (k:=1) _).mpr
  · intro s hs
    apply ev_imp.mpr
    intro le
    let : Zoom := ⟨s,pitch⟩
    let : Early := ⟨fun g => h.huge (g.of_le le), hs, sep⟩
    filter_upwards [strongCode prep run J Ph L h, weakCode prep run J L h] with _ hs hw using
      supply hs hw
  · ustd [h.order]

end Construction

lemma separate (k : ℕ) : ∃ i : Hy ℕ, ¬ Std k i ∧ Std (k+1) i :=
  ⟨fresh k, not_std_fresh, std_fresh (Nat.lt_succ_self _)⟩

lemma tiny (k : ℕ) : ∃ x : Hy ℝ,
    Huge k x⁻¹ ∧ Std (k+1) x ∧ Ev (0 < x) ∧ x ≺[Budget.level k] 1 := by
  obtain ⟨i,hi,si⟩ := separate k
  have hu := huge_natCast_iff.mpr hi
  refine ⟨(i:ℝ)⁻¹, by simpa using hu, by ustd [si], hu.pos.mono inv_pos.mpr, ?_⟩
  apply Budget.strict_level_iff.mpr
  intro ε hε p
  filter_upwards [hu _ (hε.map (·⁻¹)), p, hu.pos] with _ l p hp
  rw [abs_one, mul_one, abs_of_pos (inv_pos.mpr hp)]
  exact (inv_lt_comm₀ hp p).mpr l

public theorem reduction (prep : Preparation) (run : Dispatch) : Theory where
  placement J Ph L := by
    obtain ⟨I,hI,sI⟩ := separate 0
    obtain ⟨θ,-,s,pos,g⟩ := tiny 1
    obtain ⟨p,sep,_⟩ := tiny 2
    obtain ⟨i,h⟩ := placementOf prep run J Ph L (show Levels I θ from ⟨hI,sI,s,pos,g⟩) sep
    exact ⟨i,i,i,h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Placement
