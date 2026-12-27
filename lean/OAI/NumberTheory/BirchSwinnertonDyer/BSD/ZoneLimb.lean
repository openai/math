module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.ScaleRay

/-!
# Zone windows as limbs, reindexing and scaling

Use a zone window as a limb of a larger zone window, compatibly
with splitting. The limb window is definitionally the window of
the smaller zone. Under a splitting, the twist join is compatible
with baselines and scaling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P4 P6 SharedCat P6.Motion BSD.Bound Log P2

variable {C : Context} {s t z : Finset ℝ} {I J K : Type}

namespace P4.Context.Zone

/-- Canonical limb. -/
@[instance_reducible]
def limb (ht : C.Zone t) (i : s ⊆ t) (u : I → ℝ) : (ht.wx u).Limb where
  I := ↥s
  B _ := C.ax s
  allows _ := (ht.mono i).allows
  e := incZone i
  sub _ := ⟨C.model.spread_mono i, fun _ => rfl⟩

section
variable (ht : C.Zone t) (u : I → ℝ)

lemma limb_top : ht.limb (s := t) le_rfl u = .top _ := rfl
lemma limb_nest (i : z ⊆ s) (j : s ⊆ t) :
    (ht.limb j u).nest ((ht.mono j).limb i u) = ht.limb (i.trans j) u := rfl
lemma limb_wx (i : s ⊆ t) : (ht.limb i u).wx = (ht.mono i).wx u := rfl
lemma limb_e (i : s ⊆ t) : (ht.limb i u).e = incZone i := rfl
end

variable {u : I → ℝ} {v : J → ℝ} {w : K → ℝ}
variable (ht : C.Zone t) (r : J → I) (hr : Lin v (u ∘ r))

/-- Canonical step reindexing rows. -/
@[instance_reducible]
def step (ht : C.Zone t) (r : J → I) (hr : Lin v (u ∘ r)) :
    (ht.wx u).Step (ht.wx v) :=
  (ht.wx u).pullStep r _ (Budget.basic_linLe_reindex hr)

@[simp] lemma step_r : (ht.step r hr).r = r := rfl
@[simp] lemma step_e : (ht.step r hr).e = .refl _ := rfl

lemma step_refl : ht.step id (Lin.refl u) = .refl _ := rfl
lemma step_trans (q : K → J) (hq : Lin w (v ∘ q)) :
    (ht.step r hr).trans (ht.step q hq) = ht.step (r ∘ q) (hq.trans (hr.comp q)) := rfl

@[simp] lemma step_word (x : I → Wrd ↥t) :
    (ht.step r hr).word x = x ∘ r :=
  funext fun _ => WW.reaxis_id _

lemma step_tm (d : (ht.wx u).T) :
    (ht.step r hr).tm d = d.reindex r (Budget.basic_linLe_reindex hr) := by
  change (_ : (ht.wx v).T).inflate _ (.refl _) = _
  simp

lemma step_tm_lin (d : (ht.wx u).T) :
    (ht.step r hr).tm.lin d = d.reindex r (Budget.basic_linLe_reindex hr) := by
  change (_ : (ht.wx v).T).extend (.refl _) = _
  simp

@[instance_reducible]
def link (i : s ⊆ t) :
    (ht.step r hr).Link (ht.limb i u) (ht.limb i v) where
  e := .refl _
  sub _ := .refl _
  square := rfl

lemma link_step (i : s ⊆ t) :
    (ht.link r hr i).step = (ht.mono i).step r hr := rfl

end P4.Context.Zone

namespace P6.SplitZone

variable (d : SplitZone s t z) (hz : C.Zone z) (u : I → ℝ)

abbrev limbL := hz.limb d.sub_left u
abbrev limbR := hz.limb d.sub_right u

lemma apart : (d.limbL hz u).Apart (d.limbR hz u) :=
  fun _ => (hz.mono d.sub_left).spread_disjoint (hz.mono d.sub_right) d.disjoint

abbrev word (x : I → Wrd ↥s) (y : I → Wrd ↥t) : I → Wrd ↥z :=
  fun i => (x i).reaxis (incZone d.sub_left) * (y i).reaxis (incZone d.sub_right)

lemma joinWord (x : I → Wrd ↥s) (y : I → Wrd ↥t) :
    (d.limbL hz u).joinWord (d.limbR hz u) x y = d.word x y := rfl

variable {u}

abbrev tm (d : SplitZone s t z) (hz : C.Zone z) (u : I → ℝ) :
    TMap₂ ((hz.mono d.sub_left).wx u).T ((hz.mono d.sub_right).wx u).T (hz.wx u).T :=
  (d.limbL hz u).joinMap (d.limbR hz u)

variable (u)

lemma tm_lin₁ (x) : (d.tm hz u).lin₁ x = x.extend (incZone d.sub_left) := rfl
lemma tm_lin₂ (y) : (d.tm hz u).lin₂ y = y.extend (incZone d.sub_right) := rfl

lemma tm_flip : (d.tm hz u).flip = d.symm.tm hz u :=
  LegTwist.joinMap_flip ..

lemma tm_plain (x y) :
    d.tm hz u (LegTwist.plain x) (LegTwist.plain y) = LegTwist.plain (d.glue x y) := by
  rw [d.glue_boxplus x y (hz.wx u).ref]
  unfold tm WX.Limb.joinMap
  erw [LegTwist.joinMap_apply, LegTwist.inflate_plain, LegTwist.inflate_plain]
  erw [LegTwist.boxplus_eq]
  conv_rhs => rw [Twist.boxplus, map_sub, map_add]
  exact (add_sub_assoc (_ : (hz.wx u).T) _ _).symm

lemma tm_zero : d.tm hz u 0 0 = 0 := by
  simpa using d.tm_plain hz u 0 0

lemma tm_apply (x y) : d.tm hz u x y =
    x.extend (incZone d.sub_left) + y.extend (incZone d.sub_right) := by
  nth_rw 1 [← zero_add x, ← zero_add y]
  rw [TMap₂.add₂,TMap₂.add₁,d.tm_zero,zero_add]
  rfl

lemma tm_actual {v : J → ℝ} (S : Scale v (Budget.basic u).u)
    (x : NT v s) (y : NT v t) :
    d.tm hz u (S.actual C.R s x) (S.actual C.R t y) =
      S.actual C.R z (d.stackNT v x y) := by
  rw [Scale.actual_apply, Scale.actual_apply, Scale.actual_apply, stackNT_apply,
    Scale.tau_glue]
  exact d.tm_plain hz u (S.tau C.R s x) (S.tau C.R t y)

end P6.SplitZone

namespace P4.Context.Zone

variable (hs : C.Zone s) (u : I → ℝ)

/-- Baseline in the zone window's twists. -/
abbrev anchor (k : I → ℝ → Dock) : (hs.wx u).T :=
  LegTwist.plain (baseline C.R _ s k)

lemma anchor_le (k : I → ℝ → Dock) : hs.anchor u k ≤ .base (hs.wx u).ref :=
  LegTwist.plain.monotone' (baseline_le ..)

lemma actual_reference {v : J → ℝ} (S : Scale v (Budget.basic u).u) :
    S.actual C.R s (reference C.R v s) = hs.anchor u S.dock := by
  rw [Scale.actual_apply,Scale.tau_reference]
  rfl

lemma anchor_congr {k l : I → ℝ → Dock} (h : ∀ i, Set.EqOn (k i) (l i) (s : Set ℝ)) :
    hs.anchor u k = hs.anchor u l :=
  congrArg LegTwist.plain (baseline_congr _ _ _ _ _ h)

lemma step_anchor {v : J → ℝ} (r : J → I) (hr : Lin v (u ∘ r)) (k : I → ℝ → Dock) :
    (hs.step r hr).tm (hs.anchor u k) = hs.anchor v (k ∘ r) := by
  rw [step_tm]
  unfold anchor
  erw [← reindex_baseline _ (hs.wx u).b.u _ _ r (Budget.basic_linLe_reindex hr).lin]
  rfl

lemma anchor_full : hs.anchor u (fun _ _ => Dock.full) = .base (hs.wx u).ref :=
  congrArg LegTwist.plain (baseline_full ..)

end P4.Context.Zone

lemma P6.SplitZone.tm_anchor (d : SplitZone s t z) (hz : C.Zone z)
    (u : I → ℝ) (k : I → ℝ → Dock) :
    d.tm hz u ((hz.mono d.sub_left).anchor u k) ((hz.mono d.sub_right).anchor u k) =
      hz.anchor u k :=
  (d.tm_plain hz u ..).trans (congrArg LegTwist.plain (d.glue_baseline _ _ k))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
