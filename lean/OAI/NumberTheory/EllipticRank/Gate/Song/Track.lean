module
public import OAI.NumberTheory.EllipticRank.Gate.Move.Tune

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

/-- A good trace/foot pair for entropy estimates. -/
structure Frame (t : Theater) (r : Shard) where
  τ : (t.lab r).Trace
  deck : Exact (t.Ω r)
  good : τ.Good deck

@[reducible] local instance stringMod {t : Stage} {r : Shard} (a : Shape (t.g r)) :
    Module (t.g r).𝕜 a.Sig := a.mod

namespace Frame
variable {t : Theater} {r : Shard} (F : t.Frame r)

def strings (a : Shape (t.g r)) : AddSubgroup (t.Ω r → a.Label) where
  carrier := {f | t.Tune a f ∧ F.τ.Live F.deck f}
  add_mem' h g := ⟨h.1.add g.1,h.2.map₂ g.2 (·+·)⟩
  neg_mem' h := ⟨h.1.neg,h.2.map (- ·)⟩
  zero_mem' := ⟨.zero,live_zero⟩

/-- A live and tuned signal. -/
def Track (a : Shape (t.g r)) := ↥(F.strings a)

variable {F} {a b c : Shape (t.g r)}

instance : AddCommGroup (F.Track a) := by unfold Track; infer_instance

namespace Track

abbrev sig (x : F.Track a) := (Subtype.val x : t.Ω r → a.Label)

lemma tune (x : F.Track a) : t.Tune a x.sig := x.2.1
lemma live (x : F.Track a) : F.τ.Live F.deck x.sig := x.2.2

abbrev H (x : F.Track a) := F.τ.H F.deck x.sig

lemma cap (x : F.Track a) : x.H ≤ a.vol := x.tune.cheap.H F.good x.live

lemma mono {x : F.Track a} {y : F.Track b} (h : ∀ u v, y.sig u = y.sig v → x.sig u = x.sig v) :
    x.H ≤ y.H := F.good.H_mono y.live h

lemma pair_bound {x : F.Track a} {y : F.Track b} {z : F.Track c}
    (h : ∀ u v, x.sig u = x.sig v → y.sig u = y.sig v → z.sig u = z.sig v) :
    z.H ≤ x.H + y.H :=
  (F.good.H_mono (x.live.pair y.live) fun u v e =>
    h u v (Prod.mk.inj e).1 (Prod.mk.inj e).2).trans
    (F.good.H_pair x.live y.live)

lemma triangle (x y : F.Track a) : (x+y).H ≤ x.H + y.H :=
  pair_bound (fun _ _ => congrArg₂ (·+·))

lemma triangle_sub (x y : F.Track a) : (x-y).H ≤ x.H + y.H :=
  pair_bound (fun _ _ => congrArg₂ (·-·))

lemma compare (x y : F.Track a) : x.H ≤ y.H + (x-y).H := by
  simpa using triangle y (x-y)

lemma change_le {x y : F.Track a} (h : Agree x.sig y.sig) : x.H ≤ y.H := by
  simpa using F.good.H_compare x.live y.live ((agreed_at h.symm 1 F.τ).up Test.snd_le)

lemma change {x y : F.Track a} (h : Agree x.sig y.sig) : x.H = y.H :=
  (change_le h).antisymm (change_le h.symm)

lemma zero : (0 : F.Track a).H = 0 :=
  F.good.H_zero fun _ _ => rfl

lemma dist_symm (x y : F.Track a) : (x-y).H ≤ (y-x).H := by
  rw [← neg_sub y x]
  exact mono fun _ _ => congrArg (- ·)

lemma dist_triangle (x y z : F.Track a) : (x-z).H ≤ (x-y).H + (y-z).H := by
  simpa using triangle (x-y) (y-z)

lemma ext {x y : F.Track a} (h : ∀ u i, x.sig u i = y.sig u i) : x = y :=
  Subtype.ext (funext fun u => funext (h u))

def map (x : F.Track a) (e : a.Hom b) : F.Track b :=
  ⟨_,x.tune.map e, x.live.map (fun (z : a.Label) i => e (z i))⟩

lemma map_cap (x : F.Track a) (e : a.Hom b) : (x.map e).H ≤ x.H :=
  mono fun _ _ => congrArg (fun (z : a.Label) i => e (z i))

@[simp] lemma map_zero (x : F.Track a) : x.map (0 : a.Hom b) = 0 := rfl

@[simp] lemma map_id (x : F.Track a) : x.map LinearMap.id = x := rfl

@[simp] lemma map_neg (x : F.Track a) (e : a.Hom b) : x.map (-e) = -x.map e := rfl

lemma map_comp (x : F.Track a) (e : a.Hom b) (f : b.Hom c) :
    x.map (f.comp e) = (x.map e).map f := rfl

lemma add_map (x y : F.Track a) (e : a.Hom b) : (x+y).map e = x.map e + y.map e :=
  ext fun _ _ => map_add e _ _

lemma sub_map (x y : F.Track a) (e : a.Hom b) : (x-y).map e = x.map e - y.map e :=
  ext fun _ _ => map_sub e _ _

def pair (x : F.Track a) (y : F.Track b) : F.Track (a.prod b) :=
  ⟨_,x.tune.prod y.tune,x.live.map₂ y.live (fun (p : a.Label) (q : b.Label) i => (p i,q i))⟩

abbrev fst (x : F.Track (a.prod b)) := x.map (b := a) (LinearMap.fst _ _ _)
abbrev snd (x : F.Track (a.prod b)) := x.map (b := b) (LinearMap.snd _ _ _)

lemma pair_cap (x : F.Track a) (y : F.Track b) : (x.pair y).H ≤ x.H + y.H :=
  pair_bound (fun _ _ => congrArg₂ (fun (p : a.Label) (q : b.Label) i => (p i,q i)))

/-- At depth one, hear x from s for the indicated fee, foot retained. -/
def Listen (x : F.Track a) (cost : ℝ) (s : F.Track b) : Prop :=
  F.τ.May (tap x.sig 1) (F.deck.stamp 0 + tap s.sig 1) cost

namespace Listen
variable {s : F.Track b} {x : F.Track a} {y : F.Track c} {d e : ℝ}

lemma entropy (h : x.Listen d s) : x.H ≤ s.H + d :=
  F.good.H_compare x.live s.live h

lemma self : x.Listen 0 x := .le Test.snd_le

lemma mono (h : x.Listen d s) (m : d ≤ e) : x.Listen e s := May.mono h m

lemma chain (h : x.Listen d s) (j : y.Listen e x) : y.Listen (d+e) s := by
  unfold Listen
  exact May.bind h (May.up j (add_le_add Test.fst_le le_rfl))

lemma by_eq (h : x.Listen d s) (e : ∀ u v, x.sig u = x.sig v → y.sig u = y.sig v) :
    y.Listen d s :=
  May.down h (Test.exact_le.mpr fun _ _ t => e _ _ (t.eq le_rfl))

lemma map (h : x.Listen d s) (e : a.Hom c) : (x.map e).Listen d s :=
  h.by_eq fun _ _ => congrArg (fun (z : a.Label) i => e (z i))

lemma fst {x : F.Track (a.prod c)} (h : x.Listen d s) : x.fst.Listen d s := h.map _
lemma snd {x : F.Track (a.prod c)} (h : x.Listen d s) : x.snd.Listen d s := h.map _

lemma pair (h : x.Listen d s) (j : y.Listen e s) :
    (x.pair y).Listen (d+e) s :=
  (May.add h j).down (Test.exact_le.mpr fun _ _ k =>
    congrArg₂ (fun (p : a.Label) (q : c.Label) i => (p i,q i))
      (k.eq Test.fst_le) (k.eq Test.snd_le))

lemma add {y : F.Track a} (h : x.Listen d s) (j : y.Listen e s) :
    (x+y).Listen (d+e) s :=
  (May.add h j).down (Test.exact_le.mpr fun _ _ k =>
    congrArg₂ (·+·) (k.eq Test.fst_le) (k.eq Test.snd_le))

lemma change {y : F.Track a} (h : x.Listen d s) (j : Agree x.sig y.sig) :
    y.Listen d s := by simpa [Listen] using (agreed_at j 1 F.τ).trans h
