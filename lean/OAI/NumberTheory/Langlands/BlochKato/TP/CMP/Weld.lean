module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Coupon
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Port

/-!
# Welding two ports

Pullback and depth reflection before cohomology.
Recall `Coupon` tracks detection and patching modulo a twist cost;
a port embeds active twists into a common slot DC.
When the coupon fee is active, this gives an honest pullback.
In particular cycles in any degree glue.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

universe u

/-- Element criterion for a pullback square. -/
structure Solder {T L R B : Type u} (p : T → L) (q : T → R)
    (s : L → B) (t : R → B) : Prop where
  comm (z : T) : s (p z) = t (q z)
  unique {z z' : T} : p z = p z' → q z = q z' → z = z'
  patch (x : L) (y : R) : s x = t y → ∃ z, p z = x ∧ q z = y

lemma Solder.patch! {T L R B : Type u} {p : T → L} {q : T → R}
    {s : L → B} {t : R → B} (w : Solder p q s t) (x y) (h : s x = t y) :
    ∃! z, p z = x ∧ q z = y := by
  obtain ⟨z,rfl,rfl⟩ := w.patch x y h
  exact ⟨z, ⟨rfl,rfl⟩, fun _ he => w.unique he.1 he.2⟩

namespace Port

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {F : Fabric R (Paint K)} {k kL kR kM : Set (Paint K)} {Z ZL ZR ZM : DC R}
  {s : Finset ℕ} {i : ℕ}

/-- The arrows realize ordinary slot maps, preserving active strands. -/
def Slides (r : Port F k Z s i) (l : Port F kL ZL s i) (p : Z ⟶d ZL) :=
  ∀ {d}, Pegs K s d → ∃ f : F.To k d kL d, r.Fits l p f.map

structure Weld (t : Port F k Z s i) (l : Port F kL ZL s i)
    (r : Port F kR ZR s i) (m : Port F kM ZM s i)
    (α : Z ⟶d ZL) (β : Z ⟶d ZR) (γ : ZL ⟶d ZM) (δ : ZR ⟶d ZM)
    (g : Paint K) : Prop where
  coupon : Coupon F k kL kR kM g
  fee : Pegs K s g
  tl : t.Slides l α
  tr : t.Slides r β
  lm : l.Slides m γ
  rm : r.Slides m δ

namespace Weld

variable {t : Port F k Z s i} {l : Port F kL ZL s i}
  {r : Port F kR ZR s i} {m : Port F kM ZM s i}
  {α : Z ⟶d ZL} {β : Z ⟶d ZR} {γ : ZL ⟶d ZM} {δ : ZR ⟶d ZM}
  {g : Paint K}

variable (w : t.Weld l r m α β γ δ g)
include w

lemma comm (z : Z) : γ.f (α.f z) = δ.f (β.f z) := by
  obtain ⟨d,hd,u,rfl⟩ := t.good.cover z
  obtain ⟨_,hl⟩ := w.tl hd
  obtain ⟨_,hr⟩ := w.tr hd
  obtain ⟨_,lm⟩ := w.lm hd
  obtain ⟨_,rm⟩ := w.rm hd
  rw [hl u, hr u, lm, rm, Fabric.To.map_trans, Fabric.To.map_trans]

lemma detect (z : Z) (hl : α.f z = 0) (hr : β.f z = 0) : z = 0 := by
  obtain ⟨d,hd,u,rfl⟩ := t.good.cover z
  have hd' : Pegs K s (d+g) := Pegs.add hd w.fee
  obtain ⟨pl,el⟩ := w.tl hd
  obtain ⟨pr,er⟩ := w.tr hd
  have d1 : pl.map.f u = 0 := l.inj hd (by rw [← el u, hl, map_zero])
  have d2 : pr.map.f u = 0 := r.inj hd (by rw [← er u, hr, map_zero])
  rw [← t.up hd hd' (w.coupon.depth_le d) u, w.coupon.detects pl pr u d1 d2, map_zero]

lemma unique {z z' : Z} (e : α.f z = α.f z') (f : β.f z = β.f z') : z = z' :=
  sub_eq_zero.mp (w.detect _ (by rw [map_sub,e,sub_self]) (by rw [map_sub,f,sub_self]))

lemma glue {d} (hd : Pegs K s d) {x : ZL} {y : ZR}
    (hx : x ∈ l.strand d) (hy : y ∈ r.strand d) (e : γ.f x = δ.f y) :
    ∃ z ∈ t.strand (d+g), α.f z = x ∧ β.f z = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hd' := hd.add w.fee
  obtain ⟨pl,hl⟩ := w.tl hd'
  obtain ⟨pr,hr⟩ := w.tr hd'
  obtain ⟨s1,lm⟩ := w.lm hd
  obtain ⟨s2,rm⟩ := w.rm hd
  rw [lm a, rm b] at e
  obtain ⟨z,hz,hz'⟩ := w.coupon.patches pl pr s1 s2 a b (m.inj hd e)
  refine ⟨_, ⟨z,rfl⟩, ?_, ?_⟩
  · rw [hl z, hz, l.up hd hd']
  · rw [hr z, hz', r.up hd hd']

lemma patch (x : ZL) (y : ZR) (e : γ.f x = δ.f y) :
    ∃ z, α.f z = x ∧ β.f z = y := by
  obtain ⟨a,ha,hx⟩ := l.good.cover x
  obtain ⟨b,hb,hy⟩ := r.good.cover y
  obtain ⟨d,hd,ad,bd⟩ := directed_mist K s a ha b hb
  obtain ⟨z,-,hz⟩ := w.glue hd (l.mono ha hd ad hx) (r.mono hb hd bd hy) e
  exact ⟨z,hz⟩

lemma solder : Solder α.f β.f γ.f δ.f :=
  ⟨w.comm, w.unique, w.patch⟩

lemma reflect {d} (hd : Pegs K s d) (z : Z)
    (hl : α.f z ∈ l.strand d) (hr : β.f z ∈ r.strand d) :
    z ∈ t.strand (d+g) := by
  obtain ⟨z',hz,lz,rz⟩ := w.glue hd hl hr (w.comm z)
  exact w.unique lz rz ▸ hz

end Weld
end Port

lemma Solder.cycles {R : Type} [Ring R] {X Y Z M : DC R}
    {p : X ⟶d Y} {q : X ⟶d Z} {s : Y ⟶d M} {t : Z ⟶d M}
    (w : Solder p.f q.f s.f t.f) (n : ℤ) :
    Solder (p.cycles n) (q.cycles n) (s.cycles n) (t.cycles n) where
  comm x := Subtype.ext (w.comm _)
  unique h k := Subtype.ext (w.unique (congrArg Subtype.val h) (congrArg Subtype.val k))
  patch y z e := by
    obtain ⟨x,h,k⟩ := w.patch y z (congrArg Subtype.val e)
    refine ⟨⟨x, ?_, ?_⟩, Subtype.ext h, Subtype.ext k⟩
    · exact w.unique (by rw [← p.p_f, h]; exact y.2.1) (by rw [← q.p_f, k]; exact z.2.1)
    · exact w.unique (by rw [← p.d_f, h,map_zero]; exact y.2.2)
        (by rw [← q.d_f, k,map_zero]; exact z.2.2)

lemma Solder.transfer {T L R B T' L' R' B' : Type u}
    {p : T → L} {q : T → R} {s : L → B} {t : R → B}
    {p' : T' → L'} {q' : T' → R'} {s' : L' → B'} {t' : R' → B'}
    (w : Solder p q s t)
    (a : T' → T) (b : L' → L) (c : R' → R) (d : B' → B)
    (ia : Function.Bijective a) (ib : Function.Injective b)
    (ic : Function.Injective c) (id : Function.Injective d)
    (hp : ∀ x, b (p' x) = p (a x)) (hq : ∀ x, c (q' x) = q (a x))
    (hs : ∀ x, d (s' x) = s (b x)) (ht : ∀ x, d (t' x) = t (c x)) :
    Solder p' q' s' t' where
  comm _ := id (by rw [hs,ht,hp,hq]; exact w.comm _)
  unique h k := ia.1 (w.unique (by rw [← hp,← hp,h]) (by rw [← hq,← hq,k]))
  patch y z e := by
    obtain ⟨x,l,r⟩ := w.patch (b y) (c z) (by rw [← hs,← ht,e])
    obtain ⟨x,rfl⟩ := ia.2 x
    exact ⟨x, ib (by rw [hp,l]), ic (by rw [hq,r])⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
