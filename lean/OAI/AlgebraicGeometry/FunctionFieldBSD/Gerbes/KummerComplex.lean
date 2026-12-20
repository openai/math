module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Carries
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.ExpU
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale

/-!
# The cochain Kummer sequence
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Function

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {X Y : Scheme.{0}} {n : ℕ}

open KummerRoot AbSh

abbrev K (n : ℕ) (X : Scheme.{0}) := (Et.coeff (ZMod n) X).Rsections

def inc (z : On n X) : K n X ⟶ₖ U X :=
  ((z.expSh.single 0).rg).comp (single.fromConst _ _ _).rg

abbrev power (n : ℕ) (X : Scheme.{0}) : U X ⟶ₖ U X :=
  ((powSh X n).single 0).rg

lemma power_f (n : ℕ) (i) (x : (U X).E i) :
    (power n X).f i x = n • x := by
  unfold power powSh
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,Hom.single_add,CxSh.Hom.rg_add]
    simp [ih]

lemma ses (z : On n X) : Cx.ShortExact (inc z) (power n X) := by
  rw [inc, ← CxSh.Hom.rg_comp]
  exact CxSh.ShortExact.rg fun p => z.ses.single 0 p

attribute [local semireducible] CxSh.Arrow.rg CxSh.Hom.rg

lemma inc_H (z : On n X) (i) (x) : (inc z).H i x = expU z i x := by
  rw [inc,Cx.Hom.comp_H]
  rfl

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg

lemma inc_pull (z : On n Y) (f : X ⟶ Y) :
    (inc (z.pull f)).comp (Et.pull (ZMod n) f) = (uPull f).comp (inc z) := by
  have hn := single.fromConst_natural 0 (EtSite.map f) (.id (ZMod n))
  rw [Cx.single.map_id] at hn
  simp only [inc,uPull,Et.pull,← CxSh.Hom.rg_arrow,Hom.single_arrow,← CxSh.Arrow.rg_comp]
  rw [CxSh.Arrow.comp_assoc,hn, ← CxSh.Arrow.comp_assoc, ← Arrow.single_comp,
    z.expSh_pull f, Arrow.single_comp,CxSh.Arrow.comp_assoc]

lemma killed_inc (z : On n X) (i) (x) :
    n • (inc z).f i x = 0 := by
  rw [← power_f]
  exact ((ses z).exact i _).mpr ⟨x,rfl⟩

lemma killed_trace1 (z : On n X) (x) :
    trace1 ((inc z).f 1 x) ^ n = 1 := by
  rw [← trace1_nsmul, killed_inc, trace1_zero]

lemma trace1_rep (z : On n X) (T : X.TL) (h : T^n = 1) :
    ∃ c, trace1 ((inc z).f 1 c) = T := by
  obtain ⟨a,rfl⟩ := trace1_bijective.2 T
  rw [← trace1_nsmul,← power_f, ← trace1_zero] at h
  obtain ⟨c,rfl⟩ := ((ses z).exact _ _).mp (trace1_bijective.1 h)
  exact ⟨c,rfl⟩

lemma trace2_rep (z : On n X) (g : X.Gerb) (h : g^n = 1) :
    ∃ x, Carries (inc z) g x := by
  obtain ⟨a,ha⟩ := trace2_bijective.2 g.unit
  have w : (power n X).f 2 a = 0 :=
    trace2_bijective.1 (by rw [power_f,trace2_nsmul,ha,← map_pow,h,map_one,trace2_zero])
  obtain ⟨c,rfl⟩ := ((ses z).exact _ _).mp w
  refine ⟨_,c,?_,rfl,ha⟩
  apply (ses z).inj
  rw [map_zero,← (inc z).comm]
  exact (cycle_iff _).mpr (ha.symm ▸ g.isGerb)

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge
