module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Recognition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Saturate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recognition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.PRE.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.Persist

/-!
# Finishing finite data

Pass to dense core, recenter, saturate. Hence the palette sits in an
entropy geometry. Detect the requested predicates there from emitting
rays at active places, then play the last prime to adjust width.

For this, the sketches must survive the recentering, and specialization
of a runner must agree. The norm support test in the saturated geometry
applied to images of local emissions gives the needed norm rigidity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open CAT _root_.CategoryTheory CategoryTheory H2 P2 Count _root_.Filter Filter SharedCat Slot

variable {σ : Scale} {F : Level} {G : Rig}
  {A : Anchored (places F) G σ} {Q : Bouquet A} {v : FPlace F}


variable {I J : Rig} {B : PRE (places F) I σ}
variable {S : Set (FPlace F)} {t : Tariff}

/-! ### Dense restriction -/

def Sketch.thin (s : Sketch B v) : Sketch B.thin v where
  mark y := s.mark y
  centered y := s.centered y
  full e _ ht := (s.full e ht).trans (B.thin_c_loc v ht _).symm
  dist_mark y z := s.dist_mark y z
  emits y z d := s.emits y z d

namespace Palette

def thin (P : Palette B S) : Palette B.thin S :=
  ⟨fun v hv => (P.sketch v hv).thin⟩

lemma Broad.thin {P : Palette B S} (hp : P.Broad t) :
    P.thin.Broad t := by
  intro r w
  obtain ⟨M,hM,x,hx⟩ := hp r w
  obtain ⟨y,rfl⟩ := B.exists_inflate hx.finite.ne
  refine ⟨M,hM,y,hx.centered,hx.norm,hx.height,?_⟩
  intro v hv h hh
  rw [B.thin_R_scale,Sketch.Writes,B.thin_c_loc v le_rfl]
  exact hx.writes v hv h hh

end Palette

/-! ### Recentering -/

variable (e : Recenter B A)

lemma emit_pi {j : Option (FPlace F)} {L M : H2.Label (some σ)}
    {x : B.st j L} {y : B.st j M} {d}
    (h : B.emits x d y) : A.emits (e.pi j x) d (e.pi j y) := by
  unfold Assignment.emits
  rw [← e.pi_ten, ← e.pi_act,h]

namespace Sketch

def ride (s : Sketch B v) : Sketch A.toBurner v where
  mark y := e.pi _ (s.mark y)
  centered y := e.centered _ (s.centered y)
  full h _ ht := by rw [s.full h ht,e.pi_anchor _ _ ht]
  dist_mark y z := by
    have h := e.dist_limit _ (s.mark y) (s.mark z)
    rw [tendsto_nhds_unique h (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun _ ht => (s.hot_dist y z ht).symm)),s.dist_mark]
  emits y z d h := emit_pi e (s.emits y z d h)

lemma Writes.ride {s : Sketch B v} {r M h z}
    (hw : s.Writes r M h z) : (s.ride e).Writes r M h (e.pi _ z) := by
  refine ⟨?_,emit_pi e hw.2⟩
  rw [← e.pi_anchor _ _ le_rfl]
  exact emit_pi e hw.1

end Sketch

namespace Palette

def ride (P : Palette B S) : Palette A.toBurner S :=
  ⟨fun v hv => (P.sketch v hv).ride e⟩

variable {A' : Anchored (places F) J σ} {Q' : Bouquet A'} {f : Step A A'}
variable (R' : Realm Q' (CC σ)) (hk : Chosen f Q')
include R' hk

lemma Runner.pi_norm {P : Palette B S} {r M x} (hx : P.Runner t r M x)
    (hv : v ∈ S) (ha : r.B.Active v.p M.width) (h : ℝ) (hh : 0 < h) :
    dist 0 (e.pi (some v) (B.R v (scale h x))) = dist 0 (B.R v (scale h x)) := by
  apply le_antisymm
  · rw [← e.pi_zero (some v) (tag (r.reel M))]
    exact e.dist_le ..
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  refine le_trans ?_ (hk.force R' ha hh.le ((hx.writes _ hv h hh).ride e)
    (e.centered _ ((B.centered_R ..).2 (hx.centered.scale _))))
  rw [B.norm_R, dist_zero_scale hh.le, mul_pow]
  exact mul_le_mul_of_nonneg_left hx.norm (sq_nonneg _)

lemma Runner.ride {P : Palette B S} {r M x} (hx : P.Runner t r M x)
    (ha : ∀ v ∈ S, r.B.Active v.p M.width) :
    (P.ride e).Runner t r M (e.pi _ x) where
  centered := e.centered _ hx.centered
  norm := by rw [e.norm]; exact hx.norm
  height := (e.height _).trans hx.height
  writes v hv h hh := by
    rw [← e.pi_scale,← e.pi_special]
    · exact (hx.writes _ hv h hh).ride e
    intro s hs
    rw [scale_scale hs.le hh.le]
    exact hx.pi_norm e R' hk hv (ha _ hv) _ (mul_pos hs hh)

lemma Broad.ride {L : Roll F} {P : Palette B L.all} (hp : P.Broad t) :
    (P.ride e).Broad t := by
  intro r w
  obtain ⟨M,hM,x,hx⟩ := hp r (max w (r.B.h * logPeriod L.q))
  obtain ⟨hw,hq⟩ := max_le_iff.mp hM
  exact ⟨M,hw,_,hx.ride e R' hk (L.active _ _ hq)⟩

end Palette

/-- Stage after saturation; ornament and rolls kept external. -/
structure Encore (t : Tariff) (σ : Scale) (F : Level) (S : Set (FPlace F)) where
  G : Rig
  A : Anchored (places F) G σ
  Q : Bouquet A
  dyadic (D) : HasDyadic (Q.set none D)
  P : Palette A.toBurner S
  finished : P.Finished t Q

variable {o : Ornament (places F)}

/-- Finish FD losing only the last prime. -/
lemma FD.finish {L : Roll F} (hfd : FD t σ F L.all o) :
    ∃ E : Encore t σ F L.core, o.On E.A.toHSystem := by
  obtain ⟨_,B,ho,P,hp⟩ := hfd
  obtain ⟨_,A,⟨e⟩⟩ := recenter B.thin B.thin_dense
  obtain ⟨_,A',ho',Q',hd,f,hk⟩ := saturate o A (e.ornament o ho.dense)
  change Chosen f Q' at hk
  obtain ⟨R'⟩ := exists_realm Q' (CC σ)
  exact ⟨⟨_,A',Q',hd,_,((hp.thin.ride e R' hk).ocean hk).finish R'⟩,ho'⟩

lemma Palette.Complete.finishUp {P : Palette A.toBurner S}
    (hp : P.Complete t) (ho : o.On A.toHSystem) :
    ∃ E : Encore t σ F S, o.On E.A.toHSystem := by
  obtain ⟨_,A',ho',Q',hd,f,hk⟩ := saturate o A ho
  change Chosen f Q' at hk
  exact ⟨⟨_,A',Q',hd,_,hp.finish hk⟩,ho'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
