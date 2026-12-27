module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops.Introductions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Menu

/-!
# Amplification of earnings

At one site. A loop repeated gives a scroll; earnings at the single letter
yield quotes. In particular, a family of loops on a label that are acts at n
represent points at every site at n.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops

open _root_.Filter Filter Topology H2 Row Approx Sync
open CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)

variable {F : Type} [Field F] [NumberField F] [Places F]
  {v : FPlace F} (σ : Scale) (z : Site v)
  {τ : Option Scale} {A : Label τ}

abbrev Tune (p : Nat.Primes) (A : Label τ) :=
  ∀ n : ℕ, Loop (CPlus p) (A n)

/-- Amplifier. -/
def amp {p : Nat.Primes} (x : Tune p A) : Scroll (rows A) (CPlus p) :=
  fun i => (Loop.pi (fun _ : Fin i.N => x i.n)).reel i.R i.t

@[simp] lemma amp_zero (p : Nat.Primes) (A : Label τ) :
    amp (0 : Tune p A) = .origin (rows A) := by
  funext i
  simp [amp]

/-- Specialization to draws. -/
def listen (x : Tune v.p A) :
    (z.siteMap σ).RowType ((labels τ F).obj A) :=
  fun i => amp x i.toTick

private lemma site_ev {P : Draw v → Prop}
    (h : ∀ᶠ R in uMany.toFilter, ∀ᶠ N in uMany.toFilter,
      ∀ᶠ t in (z.sample (R,N)).u.toFilter, P (t.draw ⟨z.n,R,N⟩)) :
    ∀ᶠ i in z.u.toFilter, P i := h

lemma listen_near (x : Tune v.p A) :
    (z.siteMap σ).Near (listen σ z x) := by
  intro ε h
  apply site_ev
  refine Eventually.of_forall fun R => ?_
  obtain ⟨c,b⟩ := (x z.n).close R
  filter_upwards [((tendsto_U_N σ z.n R).const_mul_atTop h).eventually
    (eventually_ge_atTop c)] with N a
  exact Eventually.of_forall fun _ => Loop.on_reel_pi (fun _ => b.mono a) _

private lemma site_limit {Y : Type*} [TopologicalSpace Y] {f : Draw v → Y} {y}
    (g : ℕ+ → Y) (h : ℕ+ → ℕ+ → Y)
    (l : Tendsto g uMany (𝓝 y)) (m : ∀ R, Tendsto (h R) uMany (𝓝 (g R)))
    (k : ∀ R N, Tendsto (fun t : Toss v => f (t.draw ⟨z.n,R,N⟩))
      (z.sample (R,N)).u (𝓝 (h R N))) :
    Tendsto f z.u (𝓝 y) := by
  intro s hs
  obtain ⟨t,ht,op,yt⟩ := mem_nhds_iff.mp hs
  apply site_ev
  filter_upwards [l.eventually (eventually_mem_set.mpr (op.mem_nhds yt))] with R h₁
  filter_upwards [(m R).eventually (eventually_mem_set.mpr (op.mem_nhds h₁))] with N h₂
  exact k R N (mem_of_superset (op.mem_nhds h₂) ht)

/-- A single supported sample as a temperature-limit lens. -/
private def lens (p : Pick v) : Lens (Toss v) (CPlus v.p) where
  u := p.u
  t := Toss.t
  grow := uTemp_real.comp p.temp
  atStep i := {
    Ω := Unit
    mean := Mean.eval ()
    p _ := (supply F).loc v i.t i.ω
    tf _ := ⟨(supply F).loc_realizes _ _ _, (supply F).loc_temp _ _ _, (supply F).loc_large _ _ _,
      (supply F).loc_invariant v i.t i.ω⟩ }


private lemma Price.bill (p : Pick v) {D : Type} [Finite D]
    {x : Reel Temp (CPlus v.p) D} {a} (h : Price x a)
    (u c : ℝ) (q : Toss v → EReal)
    (e : ∀ i : Toss v, (x i.t).price ((supply F).loc v i.t i.ω) / (u : EReal) - c = q i) :
    Tendsto q p.u (𝓝 ((a/u - c : ℝ) : EReal)) := by
  obtain ⟨g,val⟩ := h (lens p)
  rw [← val]
  apply (EReal.tendsto_coe.mpr ((g.limit.div_const u).sub_const c)).congr'
  filter_upwards [g.ok] with i w
  have hb : (x i.t).Bdd ((supply F).loc v i.t i.ω) := w.bdd ()
  rw [EReal.coe_sub,EReal.coe_div, ← e,hb.price_eq]
  rfl

def back {K D : Type} [NormedField K] (x y : Loop K D) (R : ℕ+) (H : ℝ) :=
  Reel.shift (fun _ => -(H) • (east:Base)) (x.reel R) * y.reel R

private lemma Price.back {K D : Type} [NormedField K] [Finite D]
    {x y : Loop K D} {R H a} (h : Price (x.meet y R H) a) :
    Price (back x y R H) a := by
  have := h.shift (fun _ => -(H) • (east:Base))
  have e : ((fun _ : Temp => H • (east:Base)) + (fun _ => -(H) • (east:Base))) = 0 := by
    funext; simp
  rwa [Loop.meet,map_mul,Reel.shift_shift,e,Reel.shift_zero] at this

private lemma copy_price {K D : Type} [NormedField K] [Finite D]
    {x y : Loop K D} {R H a} (h : Price (x.meet y R H) a) (N : ℕ) :
    Price ((Loop.pi (fun _ : Fin N => x)).meet (Loop.pi fun _ => y) R H) (N * a) := by
  rw [Loop.meet_pi]
  simpa using Price.pi (fun _ : Fin N => h)

private lemma logcard (i : Draw v) (A : Label τ) :
    Real.log (((labels τ F).obj A).shape.pull (z.siteMap σ).σ |>.card i) =
      i.N * Real.log (Nat.card (A i.n)) := by
  rw [Shape.card, ← Nat.card_eq_fintype_card]
  change Real.log (Nat.card (Fin i.N → A i.n)) = _
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]

private lemma bill_step (x y : Tune v.p A) {R N : ℕ+} {J a : ℝ}
    (h : Price ((x z.n).meet (y z.n) R (U σ ⟨z.n,R,N⟩ * J)) a) :
    Tendsto (fun t => (z.siteMap σ).bill (listen σ z x) (listen σ z y) J
        (Toss.draw ⟨z.n,R,N⟩ t))
      (z.sample (R,N)).u
      (𝓝 ((N * a / U σ ⟨z.n,R,N⟩ - J * (N * Real.log (Nat.card (A z.n))) : ℝ) : EReal)) := by
  apply Price.bill _ (copy_price h N).back
  intro i
  rw [Setup.bill,logcard]
  rfl

/-- Unit conversion: coefficient E to squared distance. -/
def power (σ : Scale) (n : ℕ) (b : ℝ) :=
  b / ((σ.k n : ℝ)^2 * σ.s n)

@[simp] lemma power_zero (n) : power σ n 0 = 0 := by simp [power]

private lemma normalized (n : ℕ) (R : ℕ+) {b B J : ℝ} (j : 0 < J) {f : ℝ → ℝ}
    (h : Tendsto (fun H => 4*H*(f H - B*H)) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ+ =>
        N * f (U σ ⟨n,R,N⟩ * J) / U σ ⟨n,R,N⟩ - J * (N * B))
      uMany (𝓝 (power σ n b / (2*J))) := by
  let k : ℝ := σ.k n
  let s := σ.s n
  apply (((h.comp ((tendsto_U_N σ n R).atTop_mul_const j)).div_const (k^2*s)).div_const
    (2*J)).congr
  intro N
  have k0 : 0 < k := Nat.cast_pos.mpr (σ.k_pos n)
  have s0 : 0 < s := σ.s_pos n
  let u := U σ ⟨n,R,N⟩
  have u2 : u^2 = k^2*(s*N/2) := by
    change (k * Real.sqrt (s*N/2))^2 = _
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hu : 0 < u := U_pos ..
  change 4 * (u*J) * (f (u*J) - B*(u*J)) / (k^2*s) / (2*J) =
    N * f (u*J) / u - J*(N*B)
  field_simp
  linear_combination 4*(f (u*J) - B*(u*J)) * u2

theorem quote_listen {x y : Tune v.p A} {b : ℝ} (h : (x z.n).Earn (y z.n) b)
    (J : ℝ) (j : 0 < J) :
    (z.siteMap σ).quote (listen σ z x) (listen σ z y) J = (power σ z.n b / (2*J) : ℝ) := by
  obtain ⟨e,l,h⟩ := h
  choose f p t using h
  apply Tendsto.limUnder_eq
  apply site_limit z (fun R => ((power σ z.n (e R) / (2*J) : ℝ) : EReal))
    (fun R N => ((N * f R (U σ ⟨z.n,R,N⟩ * J) / U σ ⟨z.n,R,N⟩ -
      J * (N * Real.log (Nat.card (A z.n))) : ℝ) : EReal))
  · exact EReal.tendsto_coe.mpr (((l.mono_left uMany_top).div_const _).div_const _)
  · exact fun R => EReal.tendsto_coe.mpr (normalized σ z.n R j (t R))
  · exact fun R _ => bill_step σ z x y (p R _ (mul_pos (U_pos ..) j))

@[simp] lemma listen_zero :
    listen σ z (0 : Tune v.p A) = .origin _ := by
  unfold listen
  rw [amp_zero]
  rfl

lemma pair_listen {x : Tune v.p A} (h : (x z.n).Act) :
    (z.siteMap σ).Pair (listen σ z x) (listen σ z x) := by
  refine ⟨listen_near σ z x,listen_near σ z x,fun J j => ?_,fun J j => ?_,fun J j => ?_⟩
  · rw [quote_listen _ _ h.self J j]
    simp
  · rw [← listen_zero,quote_listen _ _ h.left.choose_spec J j]
    simp
  · rw [← listen_zero,quote_listen _ _ h.right.choose_spec J j]
    simp

/-- Value of a tune at a site. -/
def play (x : Tune v.p A) : (stage σ z).geo.pt ((labels τ F).obj A) :=
  (stage σ z).eval _ (listen σ z x)

@[simp] lemma play_zero :
    play σ z (0 : Tune v.p A) = 0 := by
  rw [play, listen_zero, Stage.eval_origin]

abbrev radio (σ : Scale) (z : Site v) (τ : Option Scale) :=
  (stage σ z).geo.toDevice.pull (labels τ F)

namespace Tune

variable {p : Nat.Primes} {B : Label τ}

/-- Transport along permutation (using inverse for pullback). -/
def act (x : Tune p A) (e : A ≅ B) : Tune p B :=
  fun n => (x n).pull (e.hom.e n).symm

def tensor (x : Tune p A) (y : Tune p B) : Tune p (A ⊗ B) :=
  fun n => (x n).tensor (y n)

lemma amp_act (x : Tune p A) (e : A ≅ B) (i : Tick) :
    amp (act x e) i =
      Factor.pull (Labeling.permTape e.hom i.toShot).symm (amp x i) := by
  unfold amp act
  rw [Loop.reel_pi,Loop.reel_pi]
  simp

lemma amp_tensor (x : Tune p A) (y : Tune p B) (i : Tick) :
    amp (tensor x y) i =
      Factor.pull (Labeling.zip A B i.toShot).symm ((amp x).tensor (amp y) i) := by
  change (Loop.pi (fun _ : Fin i.N => (x i.n).tensor (y i.n))).reel _ _ = _
  simp [amp, Finset.prod_mul_distrib]
  rfl
private lemma eval_perm {X Y : G F} (e : X.Renum Y)
    {x : (z.siteMap σ).RowType X} {y : (z.siteMap σ).RowType Y}
    (h : (z.siteMap σ).Aligned x)
    (g : ∀ i, y i = Factor.pull (e.reix i.toTick).symm (x i)) :
    (stage σ z).eval _ y = Reg.perm e ◃ (stage σ z).eval _ x := by
  rw [← Stage.eval_act _ _ h]
  congr 1
  funext i
  rw [Reg.mat_perm_hom,SiteMap.map_perm,Scroll.act_reindex_apply]
  exact g i

variable {x : Tune v.p A} {y : Tune v.p B}

lemma play_act (h : (x z.n).Act) (e : A ≅ B) :
    play σ z (act x e) = (radio σ z τ).act e (play σ z x) := by
  change _ = (labels τ F).mapIso e ◃ play σ z x
  rw [label_iso]
  apply eval_perm _ _ _ (pair_listen σ z h).aligned
  intro i
  exact amp_act x e i.toTick

lemma play_tensor (h : (x z.n).Act) (g : (y z.n).Act) :
    play σ z (tensor x y) = (radio σ z τ).ten (play σ z x) (play σ z y) := by
  change _ = Functor.Monoidal.μIso (labels τ F) A B ◃ (play σ z x ⊗ₛ play σ z y)
  have a := pair_listen σ z h
  have b := pair_listen σ z g
  unfold play
  rw [label_μIso,← Stage.eval_tensor _ _ _ a.aligned b.aligned]
  apply eval_perm _ _ _ ((stage σ z).pair_tensor _ _ a b).aligned
  intro i
  exact amp_tensor x y i.toTick

end Tune
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Loops
