module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Bridge.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Races

/-!
# Blackboard assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha


set_option autoImplicit false

namespace Blackboard

open Filter Common P2 Geo

variable {k : Knob}

/-! ## Parameters -/

namespace Wrap

variable (s : Stage k)

def span (k : Knob) : Grain → ℕ
  | .fine => 100000*k.u^5
  | .coarse => 10*k.u^2

def expn (d : Grain) := span k d * s.n

def lo := (s.D : ℝ)⁻¹

def hi : Grain → ℝ
  | .fine => lo s
  | .coarse => s.P ^ (0.6 - 100*k.a)

def mesh : Grain → ℕ
  | .fine => s.dy (100000*k.u^4)
  | .coarse => s.dy (1000*k.u)

def jet : Grain → ℝ
  | .fine => s.P ^ (-100 * Grain.fine.c k)
  | .coarse => s.P ^ k.a

def deg := s.P ^ (6*k.a)

lemma stride_expn (d : Grain) :
    stride (expn s d) = s.dy (span k d) := (s.dy_two _).symm

lemma dvd (d : Grain) : stride (expn s d) ∣ s.D := by
  rw [stride_expn,Stage.D,s.pow_eq_dy]
  apply s.dy_dvd
  cases d <;> dsimp only [span] <;> kraces

instance (d : Grain) : NeZero (mesh s d) := by
  cases d <;> dsimp only [mesh] <;> infer_instance

private lemma meshes (n : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, ∀ d : Grain, ∃ p : Mesh s d n L, p.m = mesh s d := by
  abegin k =>
    abegin s =>
      intro d
      refine ⟨{ m := mesh s d, C := ⌈L * (1000 * L)⌉₊, large := Nat.le_ceil _, one_le := hL
                small := ?_, degree := ?_, small_prob := ?_ }, rfl⟩
      all_goals cases d <;> dsimp only [mesh, Grain.c, Grain.x] <;> races

private def bounds (C : ℝ) (g : ℕ) (d : Grain) :=
  Screen.Budget s d g (expn s d) C (1 / mesh s d)
    (lo s) (hi s d) (jet s d) (deg s)

private lemma budgets (k : Knob) (C : ℝ) (hC : 0 < C) (g : ℕ) :
    ∀ᶠ s in k.life, ∀ d, bounds s C g d := by
  abegin s 64 =>
    intro d
    constructor
    · exact hC
    · cases d <;> dsimp only [mesh] <;> positivity
    · exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (by exact_mod_cast Nat.pos_of_neZero (mesh s d)) |>.trans (by simp)
    · unfold lo; positivity
    · cases d <;> dsimp only [hi, lo] <;> positivity
    · cases d <;> dsimp only [jet] <;> positivity
    · unfold deg; positivity
    all_goals
      try simp only [Screen.cost, stride_expn]
      cases d <;>
      dsimp only [strength, jet, deg, mesh, hi, lo, expn, span,
        Grain.fee, Grain.c, Grain.x] <;>
      races

private structure Rates (g r : ℕ) (C L : ℝ) : Prop where
  meshes : ∀ d, ∃ p : Mesh s d (2*g) L, p.m = mesh s d
  budget : ∀ d, bounds s C g d
  size : 2*g + Nat.card (Grain × Fin r) ≤ k.u ^ 4
  le_jet : 1 ≤ jet s .coarse
  skipped : (g:ℝ) / jet s .coarse ≤ s.P ^ (-100 * Grain.coarse.x k)

private lemma rates (g r : ℕ) (C L : ℝ) (hC : 0 < C) (hL : 1 ≤ L) :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, Rates s g r C L := by
  abegin k =>
    abegin s =>
      constructor
      · abig; abig
        exact meshes (2*g) L hL
      · abig; exact budgets k C hC g
      · kraces
      · dsimp only [jet]
        races
      · dsimp only [jet,Grain.x]
        races

/-! ## Pack one grid -/

variable {s} {X : Surface} {O : Type} [CommRing O] {M : Sketch O X.n}
  {P : M.Pins X.g}
  {K : Level} {i : O →+* K}
  {Γ I S Y : Type} [AddCommGroup Γ] [AddCommGroup Y]
  {L C : ℝ}
  {d : Grain}
  {incl : Γ →+ X.Pt} {trans : Γ →+ Y}
  {b : BinGame s K Y}

private lemma pack [Finite I]
    (rt : Rates s X.g P.r C L)
    (B : Bridge X M) (hi' : B.Compatible i)
    (est : P.Estimates i (fun x => X.ht (B.image hi' x)) C)
    (light : Lights X.image incl trans b d (1 / mesh s d)
      (stride (expn s d)) (B.pin P))
    (low : ∀ t, X.ht (incl t) = 0)
    (H : Grid M i (expn s d) S I)
    (sound : H.Sound P b.test)
    {z : I → X.Pt} {e : Γ → I}
    (hz : ∀ j, B.image hi' (H.z j) = z j)
    (he : ∀ t, z (e t) = incl t)
    (high : ∀ j, X.ht (z j) ≤ hi s d) :
    ∃ p : Packet d b I,
      p.base = e 0 ∧
      (∀ t, p.Endpt (e t) (trans t)) ∧
      (d = .fine → ∀ (r : Request b) j j' (u : AbsPlace), u.res K = .finite r.v →
        X.Close u (r.v.abs r.π) (z j) (z j') → p.Walk r j j') ∧
      (d = .coarse → ∀ (v : FPlace K), v ∈ b.test →
        ∀ π : K, π ≠ 0 → v.abs π ≤ Real.exp (-s.P) →
        ∀ j j' (u : AbsPlace), u.res K = .finite v →
        X.Close u (v.abs π) (z j) (z j') → p.Skips v j j') := by
  -- Build cell labels.
  have : Finite S := (Nat.card_pos_iff.mp sound.card_pos).2
  have hw (t) : stride (expn s d) • B.image hi' (H.site t) ∈ Set.range (B.pin P) := by
    obtain ⟨a,ha⟩ := sound.over t
    exact ⟨a, by rw [← map_nsmul, ha, B.image_pin]⟩
  obtain ⟨label,hl⟩ := light S _ hw
  have ht (j j' : I) (t : Γ) (h : z j' - z j = incl t) :
      Screen.Tiled H (1 / mesh s d) d b label j j' (trans t) :=
    hl (z j) (z j') t h _ _
      (fun _ => by rw [← hz, ← map_add, B.image_image])
      (fun _ => by rw [← hz, ← map_add, B.image_image])
  have hself (j) : Screen.Tiled H (1 / mesh s d) d b label j j 0 := by
    rw [← map_zero trans]
    exact ht _ _ _ (by simp)

  -- Deliver.
  have hlo (t) : X.ht (B.image hi' (H.z (e t))) ≤ lo s := by
    rw [hz,he,low]
    unfold lo; positivity
  have hh (j) : X.ht (B.image hi' (H.z j)) ≤ hi s d := hz j ▸ high j
  obtain ⟨p,hp⟩ := Screen.deliver (ht := fun x => X.ht (B.image hi' x))
    (rt.budget d) b sound est (by simp)
    hh label (e 0) (hlo 0)
  refine ⟨p,hp.at_base,fun t => hp.endpt _ _ (hlo t) (ht _ _ _ ?_),?_,?_⟩
  · rw [he,he,map_zero,sub_zero]
  · rintro rfl r j j' u hu hc
    have : r.v.abs r.π ≤ 1 := r.deep.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.pos.le))
    let π : ringAt r.v := ⟨r.π, this⟩
    refine hp.walk r π rfl j j' ?_ (hh j) (hh j') ?_ (hself j) (hself j')
    · apply B.congr_of_close hi' hu
      rw [hz,hz]; exact hc
    · rw [map_sub, hz,hz]
      have q (t) : X.ht (z t) ≤ lo s := high t
      linarith only [X.ht_add_sub (z j') (z j), X.ht_nonneg (z j' + z j), q j, q j']
  · rintro rfl v hv π _ hπ j j' u hu hc
    have : v.abs π ≤ 1 := hπ.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.P_pos.le))
    let t : ringAt v := ⟨π, this⟩
    refine hp.skips v hv t j j' rt.le_jet rt.skipped hπ ?_
    apply B.congr_of_close hi' hu
    rw [hz,hz]; exact hc

/-! ## Both grains -/

private lemma card :
    Nat.card {x : X.Pt // s.D • x = 0} = s.D ^ (2 * X.g) :=
  X.A.card_ntors (algebraMap X.K Qbar) s.D

open CategoryTheory in
private lemma see (X : Surface) :
    ∃ L : ℝ, 1 ≤ L ∧ Visible X.image (2 * X.g) L := by
  have := X.closed
  have : Mono X.emb := by rw [← Sch.mono_scheme_iff]; infer_instance
  exact visible _ X.emb (algebraMap X.K Qbar)

end Wrap

open Wrap

theorem wrap (X : Surface) :
    ∃ S, ∀ᶠ k in huge, ∀ᶠ s in k.life, X.BlackboardReady S s := by
  obtain ⟨O,_,M,⟨B⟩,⟨P⟩⟩ := exists_bridge X
  obtain ⟨S,supply⟩ := B.supplies P
  obtain ⟨C,hC,est⟩ := B.estimates P
  obtain ⟨L,hL,vis⟩ := see X
  refine ⟨S,?_⟩
  filter_upwards [rates X.g P.r C L hC hL] with k hk
  filter_upwards [hk] with s rt
  intro T ne disj Γ _ incl hi ran τ hτ I J _ _ z w e f he hf hz hw
  obtain ⟨a,ha⟩ := supply.aliases (expn s .fine)
  obtain ⟨c,hc⟩ := supply.aliases (expn s .coarse)
  filter_upwards [supply.levels, supply.grids T ne disj z _ a ha,
      supply.grids T ne disj w _ c hc] with K level fine coarse
  obtain ⟨i,hi'⟩ := level
  obtain ⟨H,hH,-,H_z⟩ := fine i hi'
  obtain ⟨G,hG,-,G_z⟩ := coarse i hi'

  -- Set up the shared dial.
  choose m hm using rt.meshes
  obtain ⟨D,trans,bins,b,htrans,hbins,test,light⟩ :=
    lights vis m rt.size incl hi ran card τ hτ _ (Wrap.dvd s)
      (fun _ => B.pin P) _ hH.nonempty
  simp only [hm] at light
  rw [← test] at hH hG
  have low (t : Γ) : X.ht (incl t) = 0 :=
    X.ht_tors s.D_pos.ne' ((ran _).mp ⟨_,rfl⟩)

  obtain ⟨p,p_base,p_end,p_walk,-⟩ :=
    pack rt B hi' (est K i hi') (light .fine) low H hH H_z he hz
  obtain ⟨q,q_base,q_end,-,q_skips⟩ :=
    pack rt B hi' (est K i hi') (light .coarse) low G hG G_z hf hw
  exact ⟨D,trans,bins,b,p,q,htrans,hbins,(by rw [test]; exact fun _ => .rfl),
    p_base,q_base,p_end,q_end,p_walk rfl,q_skips rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
