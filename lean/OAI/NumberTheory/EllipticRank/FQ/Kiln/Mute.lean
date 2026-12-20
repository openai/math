module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Collect
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Hush
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Ore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input}

open Classical

def veil (p : z.P) {a} (x : Batch a) {r : z.Voices a} (t : z.Cmd r) : (H z).Zone a :=
  if h : x.Clear r ∧ z.Valid t then x.hush p h.1 t h.2 else ⊥

theorem veil_eq (p : z.P) {a} {x : Batch a} {r} (h : x.Clear r) {t : z.Cmd r} (ht : z.Valid t) :
    veil p x t = x.hush p h t ht :=
  dite_eq_left ⟨h,ht⟩

/-- Integrated mute for primitive bundles. -/
def mute (p : z.P) {a} (x : z.Ore a) {r : z.Voices a} (t : z.Cmd r) : (H z).Zone a :=
  veil p (stockpile x) t

theorem mute_eq (p : z.P) {a} {x : z.Ore a} {r}
    (h : z.Clear x r) {t : z.Cmd r} (ht : z.Valid t) :
    mute p x t = (stockpile x).hush p (stock_clear.mp h) t ht :=
  veil_eq p _ ht

theorem legal_mute :
    Legal (fun p a x r t (_ : z.Clear x r) (_ : z.Valid t) => @mute z p a x r t) := by
  simp +contextual only [mute_eq]
  legal

/-- Meter reads colength by blending. -/
theorem mute_price {p} (hp : p ∈ z.marks) {a} {r : z.Voices a} {x} (h : z.Clear x r)
    {t : z.Cmd r} (ht : z.Valid t) :
    Oracle.master.eval (z.meter p x t) =ₐ[z.G.v]
      ((red p (ingot x)).dim - (mute p x t).dim).val := by
  let row := opack fun i =>
    if Inside p i then ((stockpile x).torch i t).reader else iconst _ 0
  have meter : z.meter p x t = Oracle.blend (cloud z) row := by
    fqstd with hp
    funext w
    simp [hp,ite_apply,mul_ite,Kiln.melted]
    rfl
  rw [meter,mute_eq p h ht,ingot_eq h.1,Batch.red_eq,Batch.hush,
    ambient_dim,ambient_dim, ← reval_sub _ (by legal) (by legal)]
  apply Reads.approx
  apply reads_blend
  intro i
  rw [show row i = if Inside p i then ((stockpile x).torch i t).reader else iconst _ 0 from by
    standardize; rfl]
  change Reads _ _ _ (((localAt i).zone _).dim - ((localAt i).zone _).dim)
  rw [Batch.pan_local,Batch.cloak_local]
  split_ifs
  · exact (stockpile x).molten_reads _ _ (stock_clear.mp h) ht
  · rw [sub_self]; exact reads_zero

theorem mute_le (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      {t : z.Cmd r} (ht : z.Valid t) :
    mute p x t ≤ red p (ingot x) := by
  rw [mute_eq p h ht,ingot_eq h.1]
  exact Batch.hush_le ..

theorem mute_zero (p) {a} {r : z.Voices a} {x} (h : z.Clear x r) :
    mute p x (0 : z.Cmd r) = red p (ingot x) := by
  rw [mute_eq p h Input.valid_zero,ingot_eq h.1,Batch.hush_zero]

theorem mute_add (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      {t u : z.Cmd r} (ht : z.Valid t) (hu : z.Valid u) :
    mute p x (t+u) = mute p x t ⊓ mute p x u := by
  rw [mute_eq p h (ht.add hu),mute_eq p h ht,mute_eq p h hu,Batch.hush_add]

theorem mute_stereo (p) {a b} {r : z.Voices a} {s : z.Voices b} {x y}
      (hr : z.Clear x r) (hs : z.Clear y s)
      {t : z.Cmd r} {u : z.Cmd s} (ht : z.Valid t) (hu : z.Valid u) :
    mute p (z.prodOre x y) (z.stereo t u) = (mute p x t).prod (mute p y u) := by
  rw [mute_eq p hr ht,mute_eq p hs hu,mute,stock_prod,
    veil_eq p ((stock_clear.mp hr).pair (stock_clear.mp hs)) (ht.stereo hu),Batch.hush_stereo]

theorem mute_wait (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      {t : z.Cmd r} (ht : z.Valid t) {d} (hd : 0 ≤ d) (md : z.G.Mod d) :
    mute p x (z.waitCmd t d) = (red p (ingot x)).rollPre (z.G.res d) (mute p x t) := by
  rw [mute_eq p h (ht.waitCmd hd),mute_eq p h ht,ingot_eq h.1]
  exact (stockpile x).hush_wait p _ ht ⟨_,hd,md⟩

theorem mute_tap (p) {a} {r : z.Voices a} {x} (h : z.Clear x r) {b} (f : z.Map a b) :
    mute p x (z.tap r f) = (red p (ingot x)).ker f := by
  rw [mute_eq p h (Input.valid_tap _),ingot_eq h.1,Batch.hush_tap]

theorem mute_split (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      (mask : IPred z.loc) (W : (H z).Zone a) (hw : W ≤ red p (ingot x)) :
    (W ⊓ mute p x (z.blind r mask)) ⊔ (W ⊓ mute p x (z.blind r (z.flip mask))) = W := by
  rw [mute_eq p h (Input.valid_blind _),mute_eq p h (Input.valid_blind _)]
  rw [ingot_eq h.1] at hw
  exact Batch.hush_split _ _ _ _ _ hw
