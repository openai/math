module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Hat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shaft

/-!
# Fixed star at a ray chamber
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {I J K : Type}


open P6 Motion
open scoped P4.Snake.Perf
open P4.Snake (stake stake_eq stake_extend)

namespace P4.Context.Covers
variable {C : Context} {c} {G : EdgeKit C.R.W.arch (Cab c)}
variable {s : Finset ℝ} (h : C.Covers G s) {u : I → ℝ}

lemma tm_stake (x : ↥s) (w : Caps u) :
    (h.tm u).lin (stake x w) = (h.wx u).pole x ((Scale.cab u c).sc w) := by
  have e : (Scale.cab u c).sc w.uniform = ((Scale.cab u c).sc w).uniform :=
    Ctrl.ext (funext fun _ => (Pole.uniform_smul ..).symm)
  rw [stake_eq,h.tm_lin,Scale.lin_unary,e]
  rfl

lemma tm_pair (x y : ↥s) (w : Ctrl u Seam) :
    (h.tm u).lin (.pair x y w) = LegTwist.pair x y ((Scale.cab u c).sc w) := by
  rw [h.tm_lin,Scale.lin_pair]
  rfl

end P4.Context.Covers

namespace P6

variable {u : I → ℝ}

abbrev Rise.cab (d : Rise u) (c : ℝ) : Rise (mag u c) :=
  d.pull Prod.fst (Lin.refl _)

lemma Rise.cab_le (c : ℝ) {d t : Rise u} (h : d ≤ t) : d.cab c ≤ t.cab c := fun _ => h _

lemma Rise.exists_cab {c} (d : Rise (mag u c)) : ∃ t : Rise u, d ≤ t.cab c := by
  obtain ⟨M,-,p⟩ := d.bound.bound
  obtain ⟨t,ht⟩ := Rise.exists_bound (((Lin.const u 1).add (Lin.refl u).abs).const_mul M).exp
  exact ⟨t,fun i => Nat.cast_le (α := ℝ) |>.mp
    ((le_abs_self _).trans ((p i).trans (ht i.1)))⟩

namespace Motion

namespace Lens

variable (R : Lens)

/-- Multiple of test depth. -/
@[instance_reducible] def stride (m : ℕ+) : Rise lamp where
  val i := R.depth i + R.depth i * ((m:ℕ) - 1)
  bound := by
    simpa only [Nat.cast_add,Nat.cast_mul] using R.depth_expLin.add
      (R.depth_expLin.mul (ExpLin.const _ (((m:ℕ) - 1 : ℕ) : ℝ)))

lemma stride_apply (m : ℕ+) (i) : R.stride m i = (m : ℕ) * R.depth i := by
  calc
    _ = (1 + ((m:ℕ)-1)) * R.depth i := by change R.depth i + _ = _; ring
    _ = _ := by rw [Nat.add_sub_of_le (show 1 ≤ (m:ℕ) from m.2)]

lemma stride_mono : Monotone R.stride := by
  intro m n h i
  rw [Rise.level_apply,Rise.level_apply,R.stride_apply,R.stride_apply]
  exact Nat.mul_le_mul_right _ h

lemma stride_one (i) : R.stride 1 i = R.depth i := rfl

abbrev fund := Bgt.basic (mag lamp R.t)
abbrev charge (m) := (R.stride m).cab R.t
abbrev fuel (bi : Bool) : Spend R.fund :=
  ⟨_, (R.shaft bi).nonneg, (R.shaft bi).bound, bi⟩


lemma charge_mono : Monotone R.charge := fun _ _ h => Rise.cab_le _ (R.stride_mono h)

abbrev face (i : ℕ × Cab R.t) : Motion.Place := i.2.val

lemma fundChange : Bgt.plasma.Change R.fund R.face :=
  Bgt.change_basic _ ((Lin.const _ R.t).of_le' fun i =>
    (abs_of_nonneg (R.face i).cost_nonneg).le.trans i.2.prop)

abbrev stamp := Docking.plate ∘ R.face

lemma cofinal (d : Rise R.fund.u) :
    ∃ t : Rise lamp, d ≤ t.cab R.t :=
  Rise.exists_cab (u := lamp) (c := R.t) d

lemma orb : R.fund.Orb R.stamp :=
  Bgt.orb_plasma.reindex R.fundChange

end Lens
end Motion

namespace Epoch

variable (e : Epoch) {s : Finset ℝ}

/-- Nominal square corner twist. -/
abbrev emblem (x : ↥s) (d t : Rise u) (m : Finset Bool) : NT u s :=
  reference e.R u s + stake x (e.square d t m)


lemma emblem_mono (x : ↥s) {d t d' t' : Rise u} {m m'}
    (hd : d' ≤ d) (ht : t ≤ t') (hm : m ⊆ m') :
    e.emblem x d t m ≤ e.emblem x d' t' m' :=
  add_le_add le_rfl ((stake x).monotone' (e.square_mono hd ht hm))

lemma emblem_joint {w z} (j : SplitZone s w z) (x : ↥s) (d t : Rise u) (m) :
    j.stackNT u (e.emblem x d t m) (reference e.R u w) =
      e.emblem (incZone j.sub_left x) d t m := by
  rw [emblem,emblem,TMap₂.add₁,j.stackNT_lin₁,stake_extend,j.stackNT_apply,j.glue_reference]

/-- Single star at chamber. -/
structure Portrait (e : Epoch) (R : Ray e.R.W.arch) (_h : e.Covers R.G s) where
  q : ℝ
  A : Short s

namespace Portrait
variable {e} {R : Ray e.R.W.arch} {h : e.Covers R.G s}
variable (X : e.Portrait R h)

abbrev home := Roster.fixed e h.zone Bgt.orb_plasma X.q X.A

abbrev scene := Roster.fixed e h.zone R.orb X.q X.A

lemma scene_eq : X.scene = X.home.pull R.fundChange := rfl

lemma still : Still X.scene.w :=
  Still.ins (fun _ => .plus e.V) (fun _ => X.scene.rx) (fun _ => X.q)

abbrev Lit (d t : Rise lamp) := X.scene.Gate (d.cab R.t) (t.cab R.t)


lemma sc_square (d t : Rise lamp) (m) :
    (Scale.cab lamp R.t).sc (e.square d t m) =
      X.scene.cap (d.cab R.t) (t.cab R.t) m := by
  refine Ctrl.ext (funext fun i => ?_)
  rw [Scale.sc_apply,X.scene.cap_val, (X.scene.dil i).pole_eq]
  rfl

abbrev crest := e.emblem (u := lamp) X.scene.rx

lemma tm_hat (d t) (m) :
    h.tm lamp (X.crest d t m) = X.scene.hat (d.cab R.t) (t.cab R.t) m := by
  rw [crest,emblem,TMap.add,h.tm_reference,h.tm_stake,X.sc_square,X.scene.hat_eq]
  rfl



abbrev spur (x : ℝ) := Docking.spoke none X.A x

lemma zoom (x i) :
    (X.spur x).Zoom (R.face i).len (X.scene.spur x i) :=
  Docking.zoom_plate ..

def blade (x) (hx : x ∈ X.scene.leaves) : Cut (NT lamp s) :=
  ⟨.pair (X.scene.lx x hx) X.scene.rx (Ctrl.const _ (X.spur x).seam),
    Twist.pair_nonneg _ _ (fun _ => (X.spur x).seam_nonneg)⟩

lemma tm_blade (x hx) :
    (h.tm lamp).cut (X.blade x hx) = X.scene.edge (X.scene.lx x hx) := by
  apply Subtype.ext
  rw [blade,TMap.coe_cut]
  erw [h.tm_pair]
  apply congrArg
  exact Ctrl.ext (funext fun i =>
    ((X.scene.lay.seam_apply (X.scene.lx_pose x hx) i).trans (X.zoom x i).seam).symm)

lemma trayOK : h.TrayOK (u := lamp) X.scene.tray := by
  refine ⟨X.still,fun p hp => ?_⟩
  obtain ⟨x,hx,rfl⟩ := X.scene.mem_ps.mp hp
  exact ⟨_,X.tm_blade x hx⟩


lemma exists_threshold : ∃ n, X.scene.head ≤ (Rise.const lamp n).cab R.t := by
  obtain ⟨c,-,h⟩ := X.scene.head_bound
  exact ⟨⌈c⌉₊,fun i => Nat.cast_le (α := ℝ) |>.mp
    ((h i).trans ((mul_one c).le.trans (Nat.le_ceil c)))⟩

def threshold := X.exists_threshold.choose

abbrev thresh := Rise.const lamp X.threshold

lemma deep {d} (h : X.thresh ≤ d) : X.scene.head ≤ d.cab R.t :=
  X.exists_threshold.choose_spec.trans (Rise.cab_le _ h)

def high (d : Rise lamp) := (R.cofinal (X.scene.override (d.cab R.t))).choose

lemma lit {d t} (hd : X.thresh ≤ d) (ht : X.high d ≤ t) : X.Lit d t :=
  X.scene.gate (X.deep hd) ((R.cofinal (X.scene.override _)).choose_spec.trans (Rise.cab_le _ ht))

lemma Lit.monoHigh {X : e.Portrait R h} {d t t'} (g : X.Lit d t) (ht : t ≤ t') :
    X.Lit d t' :=
  g.rise (Rise.cab_le _ ht)

end Portrait
end Epoch
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
