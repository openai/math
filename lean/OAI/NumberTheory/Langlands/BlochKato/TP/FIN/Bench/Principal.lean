module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rig
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Wharf

/-!
The principal parts of each eligible fan.
Laws phrased on cap tails at modes, already rationalized.
They hold for every width supported in S.

Fan X with root x, cuts L, patch level r.
We allow equalities on x,L since in the finite fan calculus
we use several presentations of the same cuts.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Board

namespace Bench

abbrev Places (Q : Bench A p I) := Mode p Q.S

structure Site (Q : Bench A p I) (X : Fan) (x : ℕ) (L : Set (Paint K)) : Prop where
  room : Room Q.b Q.J X
  root : X.root = x
  cut : X.cut K = L

structure Principal (Q : Bench A p I) where
  ob : Fan → Ob A.E.R
  see (X Y : Fan) : ob Y →ₗ[A.E.R] ob X
  ins (X : Fan) (x : ℕ) (r : ℝ) (L : Set (Paint K)) (d) (v : Q.Places) :
    ((Q.socket x r L).root d v.u).L p →ₗ[A.E.R] ob X

variable {Q : Bench A p I}

namespace Principal

variable (P : Q.Principal)

abbrev harbor (X) (x : ℕ) (r : ℝ) (L : Set (Paint K)) (d : Holes) : Wharf (P.ob X) Q.Places where
  G := ((Q.socket x r L).Γ d).L p
  C v := ((Q.socket x r L).root d v.u).L p
  load v := ((Q.socket x r L).load d v.u x).L p
  ins := P.ins X x r L d

structure Complete {ok} (g : Q.Cool ok) (h : ℝ) : Prop where
  narrow : 16 * Q.b.τ < h
  through {X Y Z : Fan} : X ≤ Y → Y ≤ Z → X.Short h → Y.Short h →
    ∀ z, P.see X Y (P.see Y Z z) = P.see X Z z

  runs {X x L r d} : Q.Site X x L → Level Q.b r → Here Q.S d →
    (P.harbor X x r L d).Runs
  rich {X x L r d} : Q.Site X x L → Level Q.b r → Here Q.S d →
    (Q.socket x r L).Focus d 0 → (P.harbor X x r L d).Rich

  up {X x L r d d'} (site : Q.Site X x L) (ht : Level Q.b r)
    (hd : Here Q.S d) (hd' : Here Q.S d') (i : d' ≤ d) (v : Q.Places) (z) :
    P.ins X x r L d' v (((Q.socket x r L).rise i v.u).L p z) =
      P.ins X x r L d v z

  crop {X Y x L L' r d} (s : Q.Site Y x L) (t : Q.Site X x L') (i : X ≤ Y)
    (ht : Level Q.b r) (hd : Here Q.S d)
    (c : (Q.socket x r L).Crop L') (v : Q.Places) (z) :
    P.ins X x r L' d v (c.shear p d v.u z) =
      P.see X Y (P.ins Y x r L d v z)

  restore (x : ↥Q.J) {d} (hd : Here Q.S d) (v : Q.Places) (z) :
    P.ins (.vertex x) x Q.b.C ∅ d v (((Q.restore x d).tail v.u x).L p z) =
      P.ins (.vertex x) x Q.b.a ∅ d v z

  enter (e : Edge Q.J) {d} (hd : Here Q.S d) (v : Q.Places) (z) :
    P.ins (e.long Q.b) e.x Q.b.B (Q.b.rim K e) d v
      (((Q.enter e d).tail v.u e.x).L p z) =
      P.ins (e.long Q.b) e.x Q.b.C (Q.b.rim K e) d v z

  leaf (e : Edge Q.J) {d d'} (hd : Here Q.S d) (hd' : Here Q.S d')
    (t : ok d d') (v : Q.Places) (z) :
    P.ins (e.long Q.b) e.x Q.b.B (Q.b.rim K e) d' v
      (((Q.travel e d d').across (g.toRig.turn e .c v.u)).L p
        (((Q.rightX e d).tail v.u e.y).L p z)) =
      P.see (e.long Q.b) (.vertex e.y) (P.ins (.vertex e.y) e.y Q.b.C ∅ d v z)

  veer (t : Triangle Q.J) (v : Q.Places)
    (c : (Q.xx t.j).Crop ((t.tree Q.b).cut K)) (z) :
    P.ins (t.tree Q.b) t.i.x Q.b.B ((t.tree Q.b).cut K) Q.cold v
      (((Q.veer t Q.cold Q.cold).across (g.toRig.turn_tri t v.u)).L p
        (c.shear p Q.cold v.u z)) =
      P.see (t.tree Q.b) (t.j.long Q.b)
        (P.ins (t.j.long Q.b) t.j.x Q.b.C (Q.b.rim K t.j) Q.cold v z)

end Principal

namespace Site

lemma handle {X x L} (s : Q.Site X x L) {ok} (g : Q.Rig ok)
    {r} (hr : Level Q.b r) : (Q.socket x r L).Handle p X.face :=
  g.handle s.room (s.root ▸ X.rooted) hr s.cut

lemma cold {X x L} (s : Q.Site X x L) {ok} (g : Q.Cool ok)
    {r} (hr : Level Q.b r) : (Q.socket x r L).Focus Q.cold 1 := by
  rw [←s.cut,←s.root]
  exact g.cold s.room hr

lemma vertex (x : ↥Q.J) : Q.Site (.vertex x) x ∅ :=
  ⟨.vertex x,rfl,Fan.vertex_cut ..⟩

lemma long (e : Edge Q.J) : Q.Site (e.long Q.b) e.x (Q.b.rim K e) :=
  ⟨.long e,rfl,Q.b.fan_cut ..⟩

lemma view (e : Edge Q.J) (p) : Q.Site (e.view Q.b p) e.x (Q.b.part K e p) :=
  ⟨.view e p,rfl,e.fan_cut ..⟩

lemma tree (t : Triangle Q.J) :
    Q.Site (t.tree Q.b) t.i.x ((t.tree Q.b).cut K) :=
  ⟨.tree t,rfl,rfl⟩

lemma tree' (t : Triangle Q.J) :
    Q.Site (t.tree Q.b) t.k.x ((t.tree Q.b).cut K) :=
  ⟨.tree t, congrArg Subtype.val t.root, rfl⟩

lemma crop {X Y x L L'} (s : Q.Site Y x L) (t : Q.Site X x L') (i : X ≤ Y)
    {ok} (g : Q.Rig ok) {r} (hr : Level Q.b r) :
    (Q.socket x r L).Crop L' := by
  rw [←s.cut,←t.cut]
  exact g.converts t.room s.room i (s.root ▸ Y.rooted) hr

lemma clear {X Y x L L'} (s : Q.Site Y x L) (t : Q.Site X x L')
    {ok} (g : Q.Rig ok) {r} (hr : Level Q.b r)
    {y : ℕ} (ny : y ∉ Y.face) (eq : X.face = insert y Y.face)
    {S : Seam K} (sm : S.mass = 1) (ins : L' = insert (seam y x S) L)
    (f : (Q.socket x r L).Crop L') : f.Clear :=
  have hx : x ∈ Y.face := s.root ▸ Y.rooted
  have hy : y ∈ X.face := by rw [eq]; exact Finset.mem_insert_self ..
  have tree := (t.handle g hr).tree
  (Vital.mono (g.vital (s.room.sub hx) hr) (by simpa)).clear
    (s.handle g hr) hx (t.room.sub hy) ny sm ins (eq ▸ tree) f

end Site

namespace Principal.Complete

open Function

variable {ok} {g : Q.Cool ok} {h} {P : Q.Principal}
  (c : P.Complete g h)
  {X : Fan} {x : ℕ} {L} (s : Q.Site X x L) {r} (hr : Level Q.b r)
include c s hr

lemma joint (z : ∀ v : Q.Places, ((Q.socket x r L).root Q.cold v.u).L p)
    (hz : ∑ v, P.ins X x r L Q.cold v (z v) = 0) (v) : z v = 0 := by
  obtain ⟨a,ha⟩ := (c.runs s hr Q.cold_here).exact z hz
  have e := (s.handle g.toRig hr).ΓLzero (s.cold g hr) a
  exact (ha v).symm.trans (by rw [e,map_zero])

lemma mono (v : Q.Places) : Injective (P.ins X x r L Q.cold v) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  let w : ∀ i : Q.Places, ((Q.socket x r L).root Q.cold i.u).L p := Pi.single v z
  have e : w v = z := Pi.single_eq_same ..
  rw [←e]
  refine c.joint s hr w (Finset.sum_eq_zero fun i _ => ?_) v
  by_cases a : i = v
  · subst i; rwa [e]
  · rw [show w i = 0 from Pi.single_eq_of_ne a _,map_zero]

end Principal.Complete


namespace Principal

variable (P : Q.Principal)

/-- The depth image in principal parts at level B. -/
def cloud (v : Q.Places) (X : Fan) (n : ℕ) : Submodule A.E.R (P.ob X) :=
  ((Q.socket X.root Q.b.B (X.cut K)).deep p Q.cold v.u (n*Q.D)).map
    (P.ins X X.root Q.b.B (X.cut K) Q.cold v)

variable {X Y : Fan} {x : ℕ} {L L' : Set (Paint K)} {v : Q.Places} {n : ℕ}

lemma cloud_site (s : Q.Site X x L) :
    P.cloud v X n = ((Q.socket x Q.b.B L).deep p Q.cold v.u (n*Q.D)).map
      (P.ins X x Q.b.B L Q.cold v) := by
  rw [←s.root,←s.cut]; rfl

lemma cloud_reverse (v X) : Antitone (P.cloud v X) := by
  intro n m i
  exact Submodule.map_mono ((Q.socket _ _ _).fog_anti p _ _ _
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i) Q.D.coe_nonneg))

lemma cloud_zero (s : Q.Site X x L) :
    P.cloud v X 0 = LinearMap.range (P.ins X x Q.b.B L Q.cold v) := by
  rw [P.cloud_site s,Nat.cast_zero,zero_mul,Node.deep,Node.fog_zero]
  exact LinearMap.range_eq_map .. |>.symm

namespace Complete

variable {P} {ok} {g : Q.Cool ok} {h} (c : P.Complete g h)
include c

lemma inside (s : Q.Site X x L) (z) :
    P.ins X x Q.b.B L Q.cold v z ∈ P.cloud v X n ↔
    z ∈ (Q.socket x Q.b.B L).deep p Q.cold v.u (n*Q.D) := by
  rw [P.cloud_site s]
  constructor
  · rintro ⟨z',hz',e⟩; exact c.mono s .b' v e ▸ hz'
  · exact fun hz => ⟨_,hz,rfl⟩

lemma independent (m : Room Q.b Q.J X) (z : Q.Places → P.ob X)
    (hz : ∀ v, z v ∈ P.cloud v X 0) (sum : ∑ v, z v = 0)
    (v) : z v = 0 := by
  let s : Q.Site X X.root (X.cut K) := ⟨m,rfl,rfl⟩
  simp only [P.cloud_zero s, LinearMap.mem_range] at hz
  choose w hw using hz
  rw [←hw]
  rw [c.joint s .b' w _ v, map_zero]
  simpa only [hw] using sum

lemma cloud_desc (i : X ≤ Y) (s : Q.Site Y x L) (t : Q.Site X x L')
    {z} (hz : z ∈ P.cloud v Y n) :
    P.see X Y z ∈ P.cloud v X n := by
  let f := s.crop t i g.toRig .b'
  rw [P.cloud_site s] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  erw [←c.crop s t i .b' Q.cold_here f, c.inside t]
  exact (f.beam Q.cold).fog hw

lemma fresh (i : X ≤ Y) (s : Q.Site Y x L) (t : Q.Site X x L')
    {y : ℕ} (ny : y ∉ Y.face) (eq : X.face = insert y Y.face)
    {S : Seam K} (sm : S.mass = 1) (ins : L' = insert (seam y x S) L)
    {z} (hz : z ∈ P.cloud v Y 0)
    (hx : P.see X Y z ∈ P.cloud v X n) : z ∈ P.cloud v Y n := by
  let f := s.crop t i g.toRig .b'
  rw [P.cloud_zero s] at hz
  obtain ⟨a,rfl⟩ := hz
  erw [←c.crop s t i .b' Q.cold_here f, c.inside t] at hx
  rw [c.inside s]
  exact ((s.clear t g.toRig .b' ny eq sm ins f).fog
    (s.handle g.toRig .b') (t.handle g.toRig .b') (by positivity) a).mp hx

end Complete
end Principal
end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
