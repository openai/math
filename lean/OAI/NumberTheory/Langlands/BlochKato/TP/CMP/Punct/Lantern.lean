module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Backlight
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Dial

/-!
# Plain-sector presentation criterion

Sources on each face evaluating on every short fan.
Split by colors of small tiles. Detecting on a tint lets the
ordinary tuple display present the slots even with switching.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Press Function
open scoped Classical

variable {E : Point} {W : Nominal E.R} {B : Album W} (P : Press B)
  {ℓ : ℕ}

structure Lantern (H : Hue P.a ℓ) (b : P.Kind) (J : Finset ℕ) {C : Type}
    (d : Dial C P.h) extends Easel P.target.R J where
  e (s k) (a : ℕ → C) : obj s k →ₗ[P.target.R] obj s k
  congr (s k) {a c} : Match s a c → e s k a = e s k c
  ortho (s k) {a c} : ¬ Match s a c → ∀ x, e s k a (e s k c x) = 0
  ext (s k x y) : (∀ a, e s k a x = e s k a y) → x = y
  select {s t : Finset ℕ} (i : s ⊆ t) (k l a x) :
    e t l a (arr i k l (e s k a x)) = e t l a (arr i k l x)
  see (s k) (D : ShortFan P.h) :
    D.val.face = s → (obj s k →ₗ[P.target.R] (P.germ b).val D)
  onto (s k D p) : Surjective (see s k D p)
  carry {s t : Finset ℕ} (i : s ⊆ t) (k l)
    {D F : ShortFan P.h} (p q) (a : D ≤ F) (x) :
    P.plain (Fan.test_mono a) (see s k F q x).val =
      (see t l D p (arr i k l x)).val
  stays (s k D p a x) :
    see s k D p x = 0 → see s k D p (e s k a x) = 0
  touch (s k D p a x) :
    see s k D p (e s k a x) ≠ 0 → d.Touch J a D.val
  spin : C × ℤ → (ZMod ℓ)ˣ
  tint (s k D p u) : d.Hit J u D.val →
    ∃ X, ∃ q : X ≤ D.val.test,
      (∀ g ∈ X.labels, ∀ j ∈ s,
        H.χ (g D.val.root * (g j)⁻¹) = spin (u D.val.root) * (spin (u j))⁻¹) ∧
      ∀ x, P.plain q (see s k D p x).val = 0 →
        see s k D p (e s k (baseColor u) x) = 0

namespace Lantern

variable {P} {H : Hue P.a ℓ} {b : P.Kind} {J : Finset ℕ} {C : Type}
  {d : Dial C P.h} (L : Lantern P H b J d)
  {s t : Finset ℕ} {D F : ShortFan P.h} {u : Tape C}

theorem idemp (s k a x) : L.e s k a (L.e s k a x) = L.e s k a x := by
  have q := L.select (show s ⊆ s from le_rfl) k k a x
  rwa [L.self,L.self] at q

private theorem lower {R : Type} [Ring R] {X Y Z : Ob R}
    (f : X →ₗ[R] Y) (sur : Surjective f)
    (g : X →ₗ[R] Z) (ker : f.ker ≤ g.ker) :
    ∃ e : Y →ₗ[R] Z, ∀ x, e (f x) = g x :=
  let a := f.quotKerEquivOfSurjective sur
  ⟨(f.ker.liftQ g ker).comp a.symm.toLinearMap,
    fun x => congrArg (f.ker.liftQ g ker) (a.symm_apply_apply (f.ker.mkQ x))⟩

theorem desc (a : ℕ → C) (D : ShortFan P.h) :
    ∃ f : (P.germ b).val D →ₗ[P.target.R] (P.germ b).val D,
      ∀ s k p x, f (L.see s k D p x) = L.see s k D p (L.e s k a x) := by
  by_cases j : InPlay J D
  · let y := L.see D.val.face j.face D rfl
    obtain ⟨f,g⟩ := lower y (L.onto _ _ _ _)
      (y.comp (L.e _ _ a)) (fun x h => L.stays _ _ D rfl a x h)
    refine ⟨f,fun s _ p x => ?_⟩
    subst s
    exact g x
  · exact ⟨0,fun s k p => (j (p.le.trans k.sub)).elim⟩

def proj (a D) := (L.desc a D).choose

theorem proj_see (s k D p a x) :
    L.proj a D (L.see s k D p x) = L.see s k D p (L.e s k a x) :=
  (L.desc a D).choose_spec ..

theorem sum_e [Fintype C] (s : Finset ℕ) (k)
    (a : (s → C) → ℕ → C) (ha : ∀ v (i : s), a v i = v i) (x) :
    ∑ v, L.e s k (a v) x = x := by
  apply L.ext
  intro c
  let v (i : s) := c i
  rw [map_sum,Finset.sum_eq_single v]
  · rw [L.congr s k (show Match s (a v) c from fun i h => ha v ⟨i,h⟩),L.idemp]
  · intro w _ n
    apply L.ortho
    exact fun m => n (funext fun i => (ha w i).symm.trans (m i i.prop).symm)
  · simp

theorem proj_ext [Finite C] (j : InPlay J D) {x y}
    (g : ∀ a, L.proj a D x = L.proj a D y) : x = y := by
  obtain ⟨x,rfl⟩ := L.onto _ j.face D rfl x
  obtain ⟨y,rfl⟩ := L.onto _ j.face D rfl y
  let := Fintype.ofFinite C
  let a (v : D.val.face → C) (i) := if h : i ∈ D.val.face then v ⟨i,h⟩ else v ⟨_,D.val.rooted⟩
  have q := L.sum_e D.val.face j.face a (fun _ i => dite_eq_left i.prop)
  rw [← q x,← q y,map_sum,map_sum]
  simp_rw [← proj_see,g]

theorem proj_touch (j : InPlay J D) {a} (n : L.proj a D ≠ 0) : d.Touch J a D.val := by
  by_contra g
  refine n (LinearMap.ext (fun x => ?_))
  obtain ⟨x,rfl⟩ := L.onto _ j.face D rfl x
  rw [L.proj_see,LinearMap.zero_apply]
  exact not_ne_iff.mp (fun h => g (L.touch _ _ _ _ _ x h))

theorem detect (k) (p : D.val.face = s) (a) {X} (q : X ≤ D.val.test)
    (h : ∀ x, P.plain q (L.see s k D p x).val = 0 →
      L.see s k D p (L.e s k a x) = 0)
    (x y : (P.germ b).val D)
    (g : P.plain q x.val = P.plain q y.val) :
    L.proj a D x = L.proj a D y := by
  obtain ⟨x,rfl⟩ := L.onto s k D p x
  obtain ⟨y,rfl⟩ := L.onto s k D p y
  rw [← sub_eq_zero,← map_sub,← map_sub,L.proj_see]
  apply h
  rw [map_sub,Submodule.coe_sub,map_sub,g,sub_self]

/-- Twisted transition formula. -/
theorem spot (r : d.Hit J u D.val) (v : D ≤ F)
    (p : D.val.face = t) (q : F.val.face = s) (k l) (i : s ⊆ t)
    (x) :
    L.proj (baseColor u) D ((P.germ b).res v (L.see s k F q x)) =
      ink ((L.spin (u D.val.root) * (L.spin (u F.val.root))⁻¹).val)
      (L.see t l D p (L.e t l (baseColor u) (L.arr i k l x))) := by
  obtain ⟨X,h,c,g⟩ := L.tint t l D p u r
  rw [← L.proj_see,← map_ink]
  apply L.detect l p _ h g
  let w := L.spin (u D.val.root) * (L.spin (u F.val.root))⁻¹
  change P.plain h (P.move (Fan.test_mono v) (L.see s k F q x).val) =
    P.plain h (ink w.val (L.see t l D p (L.arr i k l x)).val)
  rw [← L.carry i k l p q v x]
  exact P.monochrome H h (Fan.test_mono v) w.val (fun z hz =>
    congrArg Units.val (c z hz _ (i (q.le F.val.rooted)))) (L.see s k F q x).val

theorem factor (j : InPlay J D) (v : D ≤ F) (a x) :
    L.proj a D ((P.germ b).res v (L.proj a F x)) =
      L.proj a D ((P.germ b).res v x) := by
  by_cases n : L.proj a D = 0
  · simp [n]
  obtain ⟨u,rfl,g⟩ := d.hit_exists (L.proj_touch j n)
  obtain ⟨x,rfl⟩ := L.onto _ (j.up v).face F rfl x
  rw [L.proj_see,L.spot g v rfl rfl _ j.face v.1,L.spot g v rfl rfl _ j.face v.1,L.select]

def mosaic [Finite C] : d.Mosaic J (P.germ b) where
  proj := L.proj
  congr {D} j _ _ m := LinearMap.ext (fun x => by
    obtain ⟨x,rfl⟩ := L.onto _ j.face D rfl x
    rw [L.proj_see,L.proj_see,L.congr _ _ m])
  ortho {D} j _ _ m x := by
    obtain ⟨x,rfl⟩ := L.onto _ j.face D rfl x
    rw [L.proj_see,L.proj_see,L.ortho _ _ m,map_zero]
  ext j := L.proj_ext j
  factor := L.factor
  touch j := L.proj_touch j

abbrev lens [Finite C] := L.mosaic.lens

/-- Sector easel. -/
def piece (s k a) := (L.e s k a).range

theorem mem_piece (s k a x) : x ∈ L.piece s k a ↔ L.e s k a x = x :=
  ⟨by rintro ⟨x,rfl⟩; exact L.idemp .., fun h => ⟨x,h⟩⟩

@[instance_reducible]
def slide (a : ℕ → C) : Easel P.target.R J where
  obj s k := Ob.of _ (L.piece s k a)
  arr i k l := (L.e _ l a).rangeRestrict.comp ((L.arr i k l).comp (L.piece _ k a).subtype)
  self {s} k x := Subtype.ext (by
    change L.e s k a (L.arr _ _ _ x.val) = x.val
    rw [L.self]
    exact (L.mem_piece ..).mp x.prop)
  paste i j k l m x := Subtype.ext (by
    change L.e _ m a (L.arr j l m (L.e _ l a (L.arr i k l x.val))) = _
    rw [L.select,L.paste]; rfl)

theorem killed (H : Hue P.a ℓ) (b : P.Kind) (D : ShortFan P.h) : Killed ℓ ((P.germ b).val D) :=
  fun x => Subtype.ext (P.killed_sky H.killed _ x.val)

variable [NeZero ℓ]

theorem see_onto (s k D p a) (c : (ZMod ℓ)ˣ) (x) :
    ∃ y : L.piece s k a, ink c.val (L.see s k D p y.val) = L.proj a D x := by
  obtain ⟨w,hw⟩ := L.onto s k D p (ink (c⁻¹).val x)
  refine ⟨⟨_,w,rfl⟩,?_⟩
  change ink c.val (L.see s k D p (L.e s k a w)) = _
  rw [← L.proj_see,hw,map_ink,← (killed H b D).ink_mul]
  simp [(killed H b D).ink_one]

theorem ink_zero (H : Hue P.a ℓ) (b : P.Kind) (D : ShortFan P.h) (c : (ZMod ℓ)ˣ) (x : (P.germ b).val D) :
    ink c.val x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,Punct.ink_zero]⟩
  have q := congrArg (ink (c⁻¹).val) h
  rw [← (killed H b D).ink_mul] at q
  simpa [(killed H b D).ink_one,Punct.ink_zero] using q

theorem spin_move (p : d.probe t u D) (q : d.probe s u F)
    (i : s ⊆ t) (v : D ≤ F) (k l x) :
    L.proj (baseColor u) D ((P.germ b).res v
      (ink (L.spin (u F.val.root)).val (L.see s k F q.1 x))) =
      ink (L.spin (u D.val.root)).val
        (L.see t l D p.1 (L.e t l (baseColor u) (L.arr i k l x))) := by
  by_cases n : L.proj (baseColor u) D = 0
  · rw [← L.proj_see,n]; simp [Punct.ink_zero]
  have j : InPlay J D := p.1.le.trans l.sub
  have hit := d.probe_hit p (L.proj_touch j n)
  rw [map_ink,map_ink,L.spot hit v p.1 q.1 k l i,
    ← (killed H b D).ink_mul,mul_comm]
  simp

variable [Finite C]

def display (u) : L.lens.Display u (L.slide (baseColor u)) where
  showAt s k D p := (stylus _ (L.spin (u D.val.root)).val).comp
    ((L.see s k D (L.lens.face p)).comp (L.piece s k (baseColor u)).subtype)
  dense _ _ _ _ _ := L.see_onto ..
  comm i k l _ _ p q v x := L.spin_move p q i v k l x.val

theorem show_zero (s k D p x) :
    (L.display u).showAt s k D p x = 0 ↔
      L.see s k D (L.lens.face p) x.val = 0 :=
  ink_zero H b D (L.spin _) _

variable (A : Lantern P H .laurent J d)
  (U : ProfileInk H)

/-- Pulse-colored version of the tint property. -/
def glint (pulse : C × ℤ → ℤ) (turn : ∀ a n, pulse (a,n+1) = pulse (a,n) + 1)
    (detect : ∀ s k (D : ShortFan P.h) p u, d.Hit J u D.val →
      ∃ X, ∃ q : X ≤ D.val.test,
        (∀ a ∈ X.labels, ∀ i ∈ s, ∀ j ∈ s,
          U.pulse (a j * (a i)⁻¹) = ↑(pulse (u j) - pulse (u i))) ∧
        ∀ x, P.testAt q (A.see s k D p x) = 0 →
          A.see s k D p (A.e s k (baseColor u) x) = 0) :
    Glint U A.lens where
  pulse := pulse
  turn := turn
  detect {D} k u p live := by
    obtain ⟨X,q,g,h⟩ := detect _ k.face D rfl u (d.probe_hit p (A.proj_touch k live))
    exact ⟨X,q,g,A.detect k.face rfl _ q h⟩

/-- Edge-lane detection criterion on plain sector values. -/
structure Window (u : Tape C) (i j : ℕ) (k : Face J {i,j}) (c : ℤ)
    {D : ShortFan P.h} (p : D.val.face = {i,j}) {X} (q : X ≤ D.val.test) : Prop where
  root : D.val.root = i
  color (a) : a ∈ X.labels → U.κ (a i * (a j)⁻¹) = c
  keep (x) : P.testAt q (A.see {i,j} k D p x) = 0 →
    P.testAt q (A.see {i,j} k D p (A.e _ _ (baseColor u) x)) = 0

omit [NeZero ℓ] in
theorem lane {i j k c} {p : D.val.face = {i,j}} {X} {q : X ≤ D.val.test}
    (g : A.Window U u i j k c p q) : Lane U A.lens i j u c q where
  root := g.root
  color := g.color
  stable x y h := by
    obtain ⟨z,e⟩ := A.onto _ k D p (x-y)
    rw [← sub_eq_zero,← map_sub,← map_sub,← e]
    change P.testAt q (A.proj _ D _) = 0
    rw [A.proj_see]
    apply g.keep
    rw [e,map_sub,h,sub_self]

theorem lit (u) (i j) (k)
    (edge : ∀ c : ℤ, c = 0 ∨ c = 1 → ∀ x, A.e {i,j} k (baseColor u) x = x →
      (∀ D p X, ∀ q : X ≤ (D : ShortFan P.h).val.test, d.probe {i,j} u D →
        A.Window U u i j k c p q → P.testAt q (A.see {i,j} k D p x) = 0) → x = 0)
    (nom : ∀ w, ∃ y,
      (∀ D p, A.see {i,j} k D p y = P.logo D w) ∧
      (A.e _ _ (baseColor u) y = 0 → w = 0)) :
    Lit U (A.display u) i j k where
  weight w h := by
    obtain ⟨y,e,g⟩ := nom w
    refine g (edge 1 (.inr rfl) _ (A.idemp ..) (fun D p X q r l => ?_))
    rw [← A.proj_see,e]
    exact h D r X q (A.lane U l)
  separate y h := Subtype.ext <| by
    refine edge 0 (.inl rfl) _ ((A.mem_piece ..).mp y.prop) (fun D p X q r l => ?_)
    let c := A.spin (u D.val.root)
    have z : P.testAt q (ink c.val (A.see {i,j} k D p y.val)) = 0 :=
      h D r X q (A.lane U l)
    rw [map_ink] at z
    have v := congrArg (ink (c⁻¹).val) z
    rw [← (P.killed_sky H.killed X).ink_mul] at v
    simpa [(P.killed_sky H.killed X).ink_one,Punct.ink_zero] using v

end Lantern
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
