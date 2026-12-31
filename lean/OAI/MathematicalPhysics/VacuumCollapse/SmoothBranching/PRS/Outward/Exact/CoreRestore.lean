module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CorePrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Recovering constraints from the split

For the PRS exactness step. Also, at corrected metrics, establishing the
intrinsic (linearized solvability) criterion. In its verification, a
conserved input is split by a cutoff pair; thus its individual parts need
not be conserved, but their divergences live in the overlap, and this is
the other row of the Prism joint solver. We then use Bianchi and injectivity
from the auxiliary mechanism.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll

open Render Cyl Micro House Function Set Filter
open Ultra hiding Box
open scoped ContDiff FastInstances Render.ModuleShortcut

/-! ## Constraint recovery -/

section

variable {p : ℕ} {d : VField} {g : Fabric} {B : Box}

theorem balance {a b : Fabric} (ha : IsCd 1 a) (hb : IsCd 1 b)
    (hd : divert g (a+b) = 0) :
    divert g a = -divert g b :=
  eq_neg_of_add_eq_zero_left (((divert_linear g).add ha hb).symm.trans hd)

private theorem balance_patch {e : Bool → Fabric} {J : Fabric}
    (he : ∀ i, IsCd 1 (e i)) (hj : IsCd 1 J)
    (hd : divert g (e false + e true) = 0)
    (hf : divert g (e false) + divert g J = 0) (i : Bool) :
    divert g (e i + swing i J) = 0 := by
  cases i
  · exact ((divert_linear g).add (he false) hj).trans hf
  · have h : divert g (e true) = divert g J :=
      neg_injective ((balance (he false) (he true) hd).symm.trans (eq_neg_of_add_eq_zero_left hf))
    rw [swing_true, (divert_linear g).add (he _) hj.neg, (divert_linear g).neg, h, add_neg_cancel]

local notation "Two" => Fin 2

/-- After solving both rows, recover zero total residual. -/
theorem restore {z : Circle} {e : Bool → Two → Fabric} {J : Two → Fabric}
    {c : Bool → Two → VField}
    (hs : Brick.Safe p d g B) (hz : B.addCut d g 0 = 0)
    (he : ∀ i j, IsCd 1 (e i j)) (hj : ∀ j, IsCd 1 (J j))
    (ht : ∀ i, LoopTwist p z (c i)) (hc : ∀ i j, IsCd 100 (c i j))
    (hu : ∀ i j, support (c i j) ⊆ wing i)
    (hd : ∀ j, divert g (e false j + e true j) = 0)
    (hf : ∀ j, divert g (e false j) + divert g (J j) = 0)
    (heq : ∀ i j, e i j + swing i (J j) + B.addCut d g (c i j) = 0)
    (j) :
    e false j + e true j = 0 := by
  have hc' (i) : c i = 0 := by
    have hat : zone i 0.130 = wing i := by norm_num [wing]
    refine hs z i _ (ht i) (hc i) (hat ▸ hu i) fun j => ?_
    rw [eq_neg_of_add_eq_zero_right (heq i j), (divert_linear g).neg,
      balance_patch (e := fun i => e i j) (fun i => he i j) (hj j) (hd j) (hf j), neg_zero]
  have h (i) := heq i j
  simp only [hc', Pi.zero_apply, hz, add_zero] at h
  rw [eq_neg_of_add_eq_zero_left (h false), eq_neg_of_add_eq_zero_left (h true)]
  simp

theorem restore_echo {e : Bool → Fabric} {J : Fabric} {c : Bool → VField}
    (hs : Brick.Safe p d g B) (hz : B.addCut d g 0 = 0)
    (he : ∀ i, IsCd 1 (e i)) (hj : IsCd 1 J)
    (ht : ∀ i, Echo p (c i)) (hc : ∀ i, IsCd 100 (c i))
    (hu : ∀ i, support (c i) ⊆ wing i)
    (hd : divert g (e false + e true) = 0)
    (hf : divert g (e false) + divert g J = 0)
    (heq : ∀ i, e i + swing i J + B.addCut d g (c i) = 0) :
    e false + e true = 0 := by
  have ht' (i) : LoopTwist p 1 (fun _ => c i) := by
    simp only [LoopTwist, Twisted, Circle.coe_one, cscale_one]
    exact fun _ => funext (ht i)
  exact restore (e := fun i _ => e i) (J := fun _ => J) hs hz
    (fun i _ => he i) (fun _ => hj) ht' (fun i _ => hc i)
    (fun i _ => hu i) (fun _ => hd) (fun _ => hf) (fun i _ => heq i) 0

end

theorem balance_support {g a b : Fabric} (ha : IsCd 1 a) (hb : IsCd 1 b)
    (hd : divert g (a+b) = 0) (hs : support (divert g a) ⊆ wing false)
    (ht : support (divert g b) ⊆ wing true) :
    support (divert g a) ⊆ overlap :=
  subset_inter hs (by rw [balance ha hb hd]; simpa using ht)

/-! ## Cutoff pair -/

structure Paint : Prop where
  echo (p : ℕ) (i : Bool) : Echo p (tint i)
  supp (i : Bool) : support (tint i) ⊆ wing i
  cd (i : Bool) (n : ℕ) : IsCd n (tint i)
  add {x : V 4} : x ≠ 0 → tint false x + tint true x = 1

def paint (i : Bool) (f : Fabric) : Fabric := fun x => tint i x • f x

namespace Paint

theorem pair (hp : Paint) {f : Fabric} (hf : f 0 = 0) :
    paint false f + paint true f = f := by
  funext x
  rw [Pi.add_apply, paint, paint, ← add_smul]
  by_cases hx : x = 0
  · rw [hx, hf, smul_zero]
  · rw [hp.add hx, one_smul]

variable {b : Budget} {n : ℕ} {p : Hy ℕ} {z : Hy Circle}

theorem cost (hp : Paint) (i : Bool) :
    tint i ≲g[b, room p (wing i) n] 1 :=
  room_gbound.mpr ⟨.of_forall (hp.echo p i), .of_forall (fun hx => hp.supp i hx),
    .cd_loc (((cdGauge_valid n).bound_const
      ((hp.echo 1 i).cd_mem one_pos (hp.cd i n))).mono b.base_le)⟩

variable [DilationAPI] [TorBoxAPI]

theorem bound (hp : Paint) {a : Hy ℝ} {f : Hy (Fin 2 → Fabric)} (i : Bool)
    (hn : 4 ≤ n) (hf : f ≲g[b, rooms p z univ n] a) :
    (fun j => paint i (f j)) ≲g[b, rooms p z (wing i) n] a := by
  have h := (hp.cost i).rooms_bilin hf hn
    (U := wing i) (.of_forall fun hx => hx.1) (.lsmul ℝ ℝ)
  simp only [one_mul] at h
  exact h

theorem runs (hp : Paint) (i : Bool) (hn : 4 ≤ n) :
    Runs b (room p univ n) (room p (wing i) n) (paint i) where
  linear := .of_forall {
    add := fun _ _ => funext fun _ => smul_add _ _ _
    smul := fun a f _ => funext fun x => smul_comm (tint i x) a (f x)
  }
  bound {f _} hf :=
    rooms_one_gbound.mp (hp.bound (f := fun _ => f) i hn
      (rooms_one_gbound.mpr fun _ => hf)) 0

end Paint

/-! ## Linear recovery -/

local notation "Two" => Fin 2

private theorem linear_recovery [Gravity.API]
    {p : ℕ} {z : Circle} {d : VField} {g : Fabric} {B : Box}
    {u f : Bool → Two → Fabric} {J : Two → Fabric} {c : Bool → Two → VField}
    (hs : Brick.Safe p d g B) (hz : B.addCut d g 0 = 0)
    (hg : Good g) (h3 : IsCd 3 g) (hv : grav g = 0)
    (hu : ∀ i j, IsCd 3 (u i j))
    (hf : ∀ i j, IsCd 1 (f i j)) (hj : ∀ j, IsCd 1 (J j))
    (ht : ∀ i, LoopTwist p z (c i)) (hc : ∀ i j, IsCd 100 (c i j))
    (hw : ∀ i j, support (c i j) ⊆ wing i)
    (hd : ∀ j, divert g (f false j + f true j) = 0)
    (hq : ∀ j, divert g (J j) = divert g (f false j))
    (heq : ∀ i j, gravLin g (u i j) + B.addCut d g (c i j) + swing i (J j) = f i j)
    (j) :
    gravLin g (u false j + u true j) = f false j + f true j := by
  have hx (i) (j) : IsCd 1 (gravLin g (u i j)) := gravLin_isCd hg h3 (hu i j)
  have hdiv (i) (j) : divert g (gravLin g (u i j)) = 0 := by
    have hzero : divertLin g (u i j) 0 = 0 := by funext x; simp [divertLin_eq]
    simpa [hv, hzero] using Gravity.API.bianchi_lin hg h3 (hu i j)
  rw [(gravLin_linear g).add ((hu false j).of_le (by decide)) ((hu true j).of_le (by decide))]
  apply sub_eq_zero.mp
  rw [add_sub_add_comm]
  refine restore (e := fun i j => gravLin g (u i j) - f i j) hs hz
    (fun i j => (hx i j).sub (hf i j)) hj ht hc hw (fun k => ?_) (fun k => ?_) ?_ j
  · rw [sub_add_sub_comm,
      (divert_linear g).sub ((hx _ _).add (hx _ _)) ((hf _ _).add (hf _ _)),
      (divert_linear g).add (hx _ _) (hx _ _), hd, hdiv, hdiv, add_zero, sub_zero]
  · rw [(divert_linear g).sub (hx _ _) (hf _ _), hq, hdiv, sub_add_cancel]
  · intro i k
    rw [← heq]
    abel

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℕ} {z : Circle} {A : Set (V 4)} {s : ℕ}
variable {u : Two → V 4 → E}

theorem rooms_h (hu : (rooms p z A s).mem u) (j) : (h4 s).mem (u j) :=
  (rooms_mem.mp hu).2.2 j

theorem rooms_cd [FiniteDimensional ℝ E] (hu : (rooms p z A s).mem u)
    (k : ℕ) (hk : k+3 ≤ s) (j) :
    IsCd k (u j) :=
  h4_isCd hk (rooms_h hu j)

end

section

variable [PriceAPI] {b : Budget} {p : Hy ℕ} {z : Hy Circle}
variable {d : Hy VField} {g : Hy Fabric} {B : Hy Box} {n : ℕ}
variable (hp : Price b p d g)
include hp

private theorem recover_command (hb : Amp b p B) (hn : 4 ≤ n)
    {i : Bool} {u : Hy (Two → Fabric)} {v : Hy (Two → VField)}
    (hu : u ≲g[b, rooms p z (wing i) (n+2)] 1)
    (hv : v ≲g[b, rooms p z (wing i) (n+2)] 1) :
    Ev ((rooms p z (wing i) (n+1)).mem (fun j => lin d g (u j) + v j) ∧ ∀ j,
      gravLin g (u j) + B.addCut d g (lin d g (u j) + v j) =
      B.addBand d g (u j) + B.addCut d g (v j)) := by
  have hw := ((hp.lin (by omega) (wing_ev i)).rooms.bound hu).mem
  have hl := (hp.addCut hb hn i).runs.linear
  filter_upwards [hw, (hv.rooms_lower (Nat.le_succ _)).mem, hl] with _ hw hv hl
  refine ⟨rooms_valid.add_mem hw hv, fun j => ?_⟩
  rw [hl.add (rooms_h hw j) (rooms_h hv j), Box.addBand, add_assoc]

private theorem overlap_row (hn : 4 ≤ n) {f : Hy (Bool → Two → Fabric)}
    (hf : ∀ i : Bool, f i ≲g[b, rooms p z (wing i) (n+1)] 1)
    (hd : Ev (∀ j, divert g (f false j + f true j) = 0)) :
    (fun j => divert g (f false j)) ≲g[b, rooms p z overlap n] 1 := by
  have hv i := (hp.divert hn (wing_ev i)).rooms.bound (hf i)
  obtain ⟨ht, hs, h⟩ := rooms_gbound.mp (hv false)
  refine rooms_gbound.mpr ⟨ht, ?_, h⟩
  filter_upwards [hs, (rooms_gbound.mp (hv true)).2.1, hd, (hf false).mem, (hf true).mem]
    with _ hs hs' hd ha hb j
  exact balance_support (rooms_cd ha 1 (by omega) j) (rooms_cd hb 1 (by omega) j)
    (hd j) (hs j) (hs' j)

variable [Gravity.API] (hb : Amp b p B) (hs : Ev (Brick.Safe p d g B))
variable (hv : Ev (grav g = 0)) (hpr : Prism b p d g B)
include hb hs hv hpr

theorem Prism.conserved_split (hn : 100000000 ≤ n) {f : Hy (Bool → Two → Fabric)}
    (hf : ∀ i : Bool, f i ≲g[b, rooms p z (wing i) (n+1)] 1)
    (hd : Ev (∀ j, divert g (f false j + f true j) = 0)) :
    ∃ w : Hy (Two → Fabric), w ≲g[b, rooms p z univ (n+2)] 1 ∧
      Ev (∀ j, gravLin g (w j) = f false j + f true j) := by
  have hn' : 4 ≤ n := by omega
  obtain ⟨u, v, J, hu, hc, hj, heq, hq⟩ := hpr n hn z f _ hf (overlap_row hp hn' hf hd)
  have wu i := (hu i).rooms_widen (T := univ) (.of_forall fun _ => trivial)
  refine ⟨_, rooms_evValid.add (wu false) (wu true), ?_⟩
  have hagg :
      Ev (∀ i, (rooms p z (wing i) (n+2)).mem (u i) ∧
        (rooms p z (wing i) (n+1)).mem (f i)) :=
    eventually_all.mpr fun i => (hu i).mem.and (hf i).mem
  have h3 := (hp.health 6).cost.h4_isCd (k := 3) le_rfl
  have hrc := eventually_all.mpr (fun i => recover_command hp hb hn' (hu i) (hc i))
  filter_upwards [hs, hv, hp.good, hd, hj.mem, heq, hq, hagg, h3, hrc,
      (hp.addCut hb hn' false).runs.linear]
    with _ hs hv hg hd hj heq hq hagg h3 hrc hl j
  refine linear_recovery (z := z) (u := u) (c := fun i k => lin d g (u i k) + v i k)
    hs (hl.zero (loc_valid _)) hg h3 hv
    (fun i => rooms_cd (hagg i).1 3 (by omega))
    (fun i => rooms_cd (hagg i).2 1 (by omega))
    (rooms_cd hj 1 (by omega))
    (fun i => (rooms_mem.mp (hrc i).1).1)
    (fun i => rooms_cd (hrc i).1 100 (by omega))
    (fun i => (rooms_mem.mp (hrc i).1).2.1)
    hd hq (fun i k => ?_) j
  rw [(hrc i).2 k, heq]

variable [DilationAPI] [TorBoxAPI] (ht : Paint)
include ht

theorem Prism.conserved (hn : 100000000 ≤ n) {f : Hy (Two → Fabric)}
    (hf : f ≲g[b, rooms p z univ (n+1)] 1) (hd : Ev (∀ j, divert g (f j) = 0)) :
    ∃ w : Hy (Two → Fabric), w ≲g[b, rooms p z univ (n+2)] 1 ∧
      Ev (∀ j, gravLin g (w j) = f j) := by
  let q : Hy (Bool → Two → Fabric) := fun i j => paint i (f j)
  have hq : Ev (∀ j, q false j + q true j = f j) :=
    filter_all _ => fun j => ht.pair (rooms_cd ¡(hf.mem) 0 (by omega) j).1
  obtain ⟨w, hw, he⟩ := Prism.conserved_split hp hb hs hv hpr hn (f := q)
    (fun i => ht.bound i (by omega) hf) (by
      filter_upwards [hq, hd] with _ hq hd j; rw [hq, hd])
  exact ⟨w, hw, filter_all _ => fun j => ((¡he) j).trans ((¡hq) j)⟩

end

private theorem via_unit (α : ℝ) {p : ℕ} (hp : 0 < p) {g : Fabric}
    (n : ℕ) (hn : densityLevel + 3 ≤ n+2) (hn' : n+1 ≤ densityLevel + 20)
    (h : ∀ (z : Circle) (f : Two → Fabric), rooms p z univ (n+1) f 1 →
      (∀ j, divert g (f j) = 0) →
      ∃ w, (rooms p z univ (n+2)).mem w ∧ ∀ j, gravLin g (w j) = f j) :
    Intrinsic α p g := by
  intro z f ht hc hd
  have hm : (rooms p z univ (n+1)).mem f :=
    rooms_mem.mpr ⟨ht, fun _ => subset_univ _, fun j =>
      loc_mem_of_cd (Twists.cd_mem ht hp hc j) (by exact_mod_cast hn')⟩
  obtain ⟨a, ha, hr⟩ : ∃ a : ℝ, 0 < a ∧ rooms p z univ (n+1) f a :=
    let ⟨a, hr⟩ := hm
    ⟨a+1, add_pos_of_nonneg_of_pos (rooms_valid.nonneg hr) one_pos,
      rooms_valid.mono hr (le_add_of_nonneg_right zero_le_one)⟩
  have hm : rooms p z univ (n+1) (a⁻¹ • f) 1 := by
    simpa only [abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne'] using
      rooms_valid.smul a⁻¹ hr
  obtain ⟨w, hw, he⟩ := h _ _ hm (fun j => by
    rw [Pi.smul_apply, (divert_linear g).smul, hd, smul_zero])
  have hr := rooms_valid.smul_mem a hw
  refine ⟨_, (rooms_mem.mp hr).1, rooms_cd hr _ hn, fun j => ?_⟩
  rw [Pi.smul_apply, (gravLin_linear g).smul, he, Pi.smul_apply,
    smul_inv_smul₀ ha.ne', sub_self]
  exact .zero

theorem Prism.intrinsic [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.API]
    {b : Budget} {p : Hy ℕ} {d : Hy VField} {g : Hy Fabric} {B : Hy Box}
    (hpr : Prism b p d g B) (hp : Price b p d g) (hb : Amp b p B)
    (hs : Ev (Brick.Safe p d g B)) (hv : Ev (grav g = 0))
    (ht : Paint) (hpos : Ev (0 < p)) (α : ℝ) :
    Ev (Intrinsic α p g) := by
  let n := densityLevel + 1
  have hn : 100000000 ≤ n := by
    unfold n
    rw [densityLevel_eq, baseLevel_eq]
    decide
  suffices h : Ev (∀ (z : Circle) (f : Two → Fabric), rooms p z univ (n+1) f 1 →
      (∀ j, divert g (f j) = 0) →
      ∃ w, (rooms p z univ (n+2)).mem w ∧ ∀ j, gravLin g (w j) = f j) from
    filter_all _ => via_unit _ ¡hpos n le_rfl (by omega) ¡h
  refine ev_forall.mpr fun z => ev_forall.mpr fun f =>
    ev_imp.mpr fun hf => ev_imp.mpr fun hd => ?_
  obtain ⟨w, hw, he⟩ := Prism.conserved hp hb hs hv hpr ht hn (.of_ball hf) hd
  exact ev_exists.mpr ⟨w, hw.mem.and he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
