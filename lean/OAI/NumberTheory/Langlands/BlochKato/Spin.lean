module

public import OAI.NumberTheory.Langlands.BlochKato.RadialFire

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
/-!
# Equivariance of stage price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam

namespace Section.FamSym

variable {D : DivSys} {F : Fam D}
variable (σ : F.Aut) {x y : F.Model} {d : D}

lemma model_leOff (h : LeOff d x y) : LeOff d (σ.model x) (σ.model y) := by
  obtain ⟨a,p,h⟩ := h
  exact ⟨a,p, (σ.model.monotone h).trans (σ.twist_model ..).le⟩

lemma model_near (h : Near d x y) : Near d (σ.model x) (σ.model y) :=
  ⟨σ.model_leOff h.1,σ.model_leOff h.2⟩

lemma model_here (h : Here d x y) : Here d (σ.model x) (σ.model y) := by
  obtain ⟨_,e,n⟩ := h
  exact ⟨_,e,σ.model_near n⟩

end Section.FamSym

open Descent Trace ArithmeticIntersections.Packet Mark _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Section.FamSym

lemma model_adm (σ : F.Aut) {m : F.Model} (h : m.Admissible) : (σ.model m).Admissible :=
  Model.Admissible.of_floor _ ⟨m,h,fun d => by rw [←σ.twist_model,σ.chi]⟩

lemma model_far (σ : F.Aut) {i p} {m : F.Model} (h : m.Far i p) : (σ.model m).Far i p :=
  ⟨σ.model_free ▸ σ.model_near h.near,σ.model_adm h.adm,(σ.chi _).trans h.chi⟩

end Section.FamSym

namespace Cart.Meter

open Combinatorics.Langlands


variable {Γ : Type} [Group Γ]
variable [MulAction Γ F.Model]
variable (σ : Γ → F.Aut)
variable (sm : ∀ (g : Γ) m, g • m = (σ g).model m)

include sm

lemma coin_smul {m : Mint F} (h : Coin m) (g : Γ) : Coin (g • m) := by
  intro p
  rw [Pi.smul_apply,sm]
  exact (σ g).model_far (h p)

private theorem inv_far (i p) : (F.farScope i p).Invariant Γ where
  sees_smul g _ h := by
    rw [sm]
    change Near _ F.free _
    exact (σ g).model_free ▸ (σ g).model_near h
  height_smul g _ _ := by
    rw [sm]
    change (_ - _) / _ = (_ - _) / _
    rw [(σ g).charges]
  smul_base g t := by
    rw [sm]
    have e : (σ g).model ((F.farScope i p).base t) = (F.farScope i p).base t := by
      change (σ g).model (twist _ _) = _
      rw [(σ g).twist_model,(σ g).model_free]
      rfl
    rw [e]
    simp [Scope.Same,Scope.gapAt]
  smul_slide g _ _ _ _ := by
    rw [sm,sm]
    change Scope.Same _ ((σ g).model (twist _ _)) (twist _ _)
    simp [Scope.Same,Scope.gapAt]
  smul_inf g _ _ := by simp_rw [sm]; exact OrderIso.map_inf ..

attribute [local instance] Scope.liftAction
variable [Scope.ActionAPI] [F.Sound] [OrdinaryAPI]

lemma cash_smul (m : Mint F) (g : Γ) : cash (g • m) = g • cash m := by
  funext j
  exact (((F.valid_axisScope (B.far_nonneg j.1 j.2) F.free
    (B.deg_far_pos j.1 j.2)).induced Γ (inv_far σ sm ..)).smul_pt g (m j)).symm

omit sm [Scope.ActionAPI] [F.Sound] [OrdinaryAPI] in
lemma continuous_money (g : Γ) : Continuous (fun z : Money F => g • z) := by
  apply continuous_pi
  intro j
  have h : Isometry (fun x : (F.farScope j.1 j.2).Room => g • x) :=
    Isometry.of_dist_eq fun _ _ => Scope.liftAction_dist ..
  exact h.continuous.comp (continuous_apply j)

lemma rich_smul {z : Money F} (h : Rich z) (g : Γ) : Rich (g • z) := by
  apply Set.MapsTo.closure _ (continuous_money g) h
  rintro _ ⟨m,k,rfl⟩
  exact ⟨_,coin_smul σ sm k g,cash_smul σ sm m g⟩

variable [Scene F] [Gates F] {C : Cart F} [BasicAPI]
variable [ActsOnScores Γ] [MulAction Γ C.Ext] [RankAction Γ C.Ext]
variable (se : ∀ (g : Γ) x, C.ext.inc (g • x) = σ g (C.ext.inc x))
variable (A : C.Meter)

omit sm [MulAction Γ F.Model] [Scope.ActionAPI] [F.Sound] [BasicAPI] [OrdinaryAPI] in
lemma finite_smul (g : Γ) {x : Score2 C.Ext} (hx : x.FiniteStep) : (g • x).FiniteStep := by
  exact (Set.Finite.image (g • ·) hx).subset (by
    rintro _ ⟨t,rfl⟩
    exact ⟨x.ge t, Set.mem_range_self _, by simp⟩)

include A se

omit [Scope.ActionAPI] [OrdinaryAPI] in
lemma flame_smul (g : Γ) {d} (hd : 0 ≤ d) {x : Score2 C.Ext} (fx : x.FiniteStep) :
    C.flame d (g • x) = g • C.flame d x := by
  rw [sm]
  apply Model.ext
  rw [(σ g).val_model,(A.glow hd fx).val,(A.glow hd (finite_smul g fx)).val]
  have k r : σ g (F.line r).val = (F.line r).val := by rw [←(σ g).val_model,(σ g).model_line]
  simp only [(σ g).bd,OrderIso.map_iSup,Score2.toScore_smul,Score.ge_smul,External.block,se,OrderIso.map_inf,k]

variable [AxisAPI] [RRAPI] [Scope.RoomAPI]
variable {ι : Type} [Fintype ι] [Fintype B.Bad] {d : ι → B.D} (t : Tray d)

include t

omit [Scope.ActionAPI] in
lemma bill_smul (g : Γ) {x : ι → Score2 C.Ext} {m : Mint F} (fx : Fine x) (hm : Coin m) :
    C.bill d (g • x) (g • m) = g • C.bill d x m := by
  rw [sm]
  apply Paste.eq
  have p := A.paste t fx hm
  refine ⟨(σ g).model_free ▸ (σ g).model_near p.near, fun i hi => ?_⟩
  have eq : C.chips d (g • x) (g • m) i = g • C.chips d x m i := by
    rcases i with i|j
    · exact A.flame_smul σ sm se g (t.slot i).nonneg (fx i)
    · rfl
  rw [eq,sm]
  exact (σ g).model_here (p.here i hi)

lemma price_smul (x : ι → Score2 C.Ext) {z : Money F} (hz : Rich z) (g : Γ) :
    C.price d (g • x) (g • z) = C.price d x z := by
  obtain ⟨m,hm,h⟩ := hz.approx
  let y n i := (x i).binApprox n
  have c : Tendsto y atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i => (x i).tendsto_binApprox
  have c' : Tendsto (fun n => g • y n) atTop (𝓝 (g • x)) :=
    tendsto_pi_nhds.mpr fun i => ((Score2.isometry_smul g).continuous.tendsto _).comp (tendsto_pi_nhds.mp c i)
  have h' : Tendsto (fun n => cash (g • m n)) atTop (𝓝 (g • z)) := by
    simp_rw [cash_smul σ sm]
    exact ((continuous_money g).tendsto _).comp h
  have fy (n) : Fine (y n) := fun _ => Score.finiteStep_binStep ..
  refine tendsto_nhds_unique_of_eventuallyEq
    (A.limit t (rich_smul σ sm hz g) (.of_forall fun n => ⟨fun i => finite_smul g (fy n i),
      coin_smul σ sm (hm n) g⟩) c' h')
    (A.limit t hz (.of_forall fun n => ⟨fy n,hm n⟩) c h) (.of_forall fun n => ?_)
  change χ (C.bill d (g • y n) _) = _
  rw [A.bill_smul σ sm se t g (fy n) (hm n),sm]
  simp [χ]

end Cart.Meter

namespace Cart.Meter

variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable [Scene F] [Gates F] [Scope.ActionAPI]
variable {C : Cart F} {ι : Type} [Fintype ι] [Fintype B.Bad]
variable (A : C.Meter) {d : ι → B.D} (t : Tray d)
include A t

lemma price_sym (x : ι → Score2 C.Ext) {z : Money F} (hz : Rich z) (g : Sym) :
    C.price d (g • x) (g • z) = C.price d x z :=
  A.price_smul F.ren (fun _ _ => rfl) (fun _ _ => C.ext.inc_smul ..) t x hz g

lemma price_gate (h : C.Valid) (x : ι → Score2 C.Ext) {z : Money F} (hz : Rich z) (g : Circuit) :
    C.price d (g • x) (g • z) = C.price d x z :=
  A.price_smul F.gate (fun _ _ => rfl) (fun _ _ => h.ext_gate ..) t x hz g

end Cart.Meter

namespace Descent

open Cardinal Cart.Meter

variable [Scene F] [F.Sound] [OrdinaryAPI] [Scope.ActionAPI] [Finite B.Bad]

lemma Rich.apart {z : Money F} (hz : Rich z) (h : F.Localized)
    {X : Type*} [SMul Sym X] {x : X} (a : Apart x z) :
    ∃ m : ℕ → Mint F, (∀ n, Coin (m n) ∧ Apart x (m n)) ∧ Tendsto (cash ∘ m) atTop (𝓝 z) := by
  obtain ⟨m,hm,k⟩ := hz.approx
  have b n : Supported (m n) := (supported_pi (mk_le_aleph0.trans aleph0_lt_continuum.le)).mpr
    fun _ => h.model _
  choose g hg eq using fun n => (b n).relocate_fix a
  refine ⟨fun n => g n • m n,fun n => ⟨coin_smul F.ren (fun _ _ => rfl) (hm n) _,(hg n).symm⟩,?_⟩
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp (tendsto_pi_nhds.mp k j)).congr' (.of_forall fun n => ?_)
  dsimp
  rw [cash_smul F.ren (fun _ _ => rfl)]
  exact (Scope.liftAction_dist _ Sym (g n) _ _).symm.trans
    (congrArg _ (congrFun (eq n) j))

end Descent
end OAI.NumberTheory.Langlands.BlochKato
