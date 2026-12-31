module

public import OAI.NumberTheory.Langlands.AG.Higher.Run.Banner

/-!
# Combinatorial subdivision by sign patterns

Fix finitely many linear forms on nonnegative integral weights
supported among the vertices. Sample finitely many rays representing
all attainable sign/support patterns. Singular simplices are
colored by active rays, some of which may be muted. Each coherent
set of rays (common weak signs, all omitting the same vertex) gives
a room where active rays are required to lie in that set, and
optionally some subset is required to be muted. Suppose all rooms
solid. Combine them into a royal family, asking vertices outside
the relevant face, if any, all lie in the support of some one muted
ray.

For `Colors.royal`, we first uncouple "omitting a vertex" by fixing
a set to omit; use the finite meet-closed union lemma there. More
generally, fix the allowed subset of rays. As long as rays with
opposite signs remain, split into two subcomplexes by the sign on
active rays. When both sides have an appropriate muting candidate
(one ray covering all the requested vertices), then so does the
intersection: interpolate between them. Hence induct using solid
unions. If one side is infeasible, it is contained in the other (it
has no positive-vertex-count simplices in the application). At a
leaf, allowed rays have common weak signs; here vary which ray to
require muted and use the room hypothesis, again with finite
meet-closed unions.

This substitutes for iteration of blowups and choices of a triangulation.
No unimodularity is needed here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

abbrev Ray (ι : Type) := ι → ℕ
abbrev Chord (ι : Type) := Ray ι →+ ℤ

variable {ι : Type} {F : Set (Chord ι)}

def hit (w : Ray ι) : Set ι := {i | 0 < w i}

/-- A finite test set of nonnegative integral rays sampling all
nonempty-support sign/support patterns. -/
structure Band (F : Set (Chord ι)) where
  J : Type
  finite : Finite J
  val : J → Ray ι
  ne (x : J) : (hit (val x)).Nonempty
  sample (w : Ray ι) : (hit w).Nonempty → ∃ x, hit (val x) = hit w ∧
    ∀ f ∈ F, (0 ≤ f w → 0 ≤ f (val x)) ∧ (f w ≤ 0 → f (val x) ≤ 0)

attribute [instance] Band.finite

theorem band_exists [Finite ι] (h : F.Finite) : Nonempty (Band F) := by
  have := h.fintype
  let shape (w : {w : Ray ι // (hit w).Nonempty}) :=
    (hit w.val, {f : F | 0 ≤ f.val w.val}, {f : F | f.val w.val ≤ 0})
  choose v hv using fun x : Set.range shape => x.prop
  refine ⟨⟨_,inferInstance,fun x => (v x).val,fun x => (v x).prop,
    fun w hw => ?_⟩⟩
  let x : Set.range shape := ⟨shape ⟨w,hw⟩, Set.mem_range_self _⟩
  obtain ⟨e,t⟩ := Prod.mk.inj (hv x)
  obtain ⟨p,q⟩ := Prod.mk.inj t
  exact ⟨x,e,fun f hf => ⟨(Set.ext_iff.mp p ⟨f,hf⟩).mpr,(Set.ext_iff.mp q ⟨f,hf⟩).mpr⟩⟩

namespace Band
variable (b : Band F)

def charge (x : b.J) := hit (b.val x)

def high (f : Chord ι) : Set b.J := {x | 0 ≤ f (b.val x)}
def low (f : Chord ι) : Set b.J := {x | f (b.val x) ≤ 0}
def within (H : Set ι) : Set b.J := {x | b.charge x ⊆ H}

def Tone (S : Set b.J) : Prop :=
  ∀ f ∈ F, S ⊆ b.high f ∨ S ⊆ b.low f

lemma Tone.sub {b : Band F} {S T : Set b.J} (h : b.Tone S) (t : T ⊆ S) : b.Tone T :=
  fun f hf => (h f hf).imp t.trans t.trans

def Pitch (S : Set b.J) : Prop :=
  b.Tone S ∧ ∃ i, ∀ x ∈ S, i ∉ b.charge x

private def Possible (a : Set ι) (S : Set b.J) :=
  a.Nonempty → ∃ x ∈ S, a ⊆ b.charge x

private structure Mix (x y z : b.J) : Prop where
  hit : b.charge z = b.charge x ∪ b.charge y
  hi : ∀ f ∈ F, x ∈ b.high f → y ∈ b.high f → z ∈ b.high f
  lo : ∀ f ∈ F, x ∈ b.low f → y ∈ b.low f → z ∈ b.low f

private def Zone (S : Set b.J) :=
  ∀ ⦃x y z⦄, b.Mix x y z → x ∈ S → y ∈ S → z ∈ S

private lemma mix (x y : b.J) {f} (hf : f ∈ F)
    (hx : x ∉ b.low f) (hy : y ∉ b.high f) :
    ∃ z ∈ b.high f ∩ b.low f, b.Mix x y z := by
  change ¬ (f (b.val x) ≤ 0) at hx
  change ¬ (0 ≤ f (b.val y)) at hy
  let u := (-f (b.val y)).toNat
  let v := (f (b.val x)).toNat
  let w := u • b.val x + v • b.val y
  have s : hit w = b.charge x ∪ b.charge y := by
    have up : 0 < u := by unfold u; omega
    have vp : 0 < v := by unfold v; omega
    ext i
    simp [charge,hit,w,up,vp]
  have eq (g : Chord ι) : g w = ↑u * g (b.val x) + ↑v * g (b.val y) := by
    dsimp only [w]; rw [map_add,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  have e : f w = 0 := by
    rw [eq, show (u : ℤ) = -f (b.val y) by unfold u; omega,
      show (v : ℤ) = f (b.val x) by unfold v; omega, neg_mul,mul_comm,neg_add_cancel]
  obtain ⟨z,ez,p⟩ := b.sample w (by rw [s]; exact (b.ne x).mono Set.subset_union_left)
  refine ⟨z,⟨(p _ hf).1 e.ge,(p _ hf).2 e.le⟩,ez.trans s,fun g hg a d => (p _ hg).1 ?_,
    fun g hg a d => (p _ hg).2 ?_⟩ <;> rw [eq]
  · exact add_nonneg (mul_nonneg (by omega) a) (mul_nonneg (by omega) d)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) a)
      (mul_nonpos_of_nonneg_of_nonpos (by omega) d)

private lemma split {S a} {f} (hf : f ∈ F) (h : b.Zone S)
    (p : b.Possible a (S ∩ b.high f)) (q : b.Possible a (S ∩ b.low f)) :
    b.Possible a ((S ∩ b.high f) ∩ (S ∩ b.low f)) := by
  intro ha
  obtain ⟨x,⟨xs,hx⟩,xa⟩ := p ha
  obtain ⟨y,⟨ys,hy⟩,ya⟩ := q ha
  by_cases u : x ∈ b.low f
  · exact ⟨_, ⟨⟨xs,hx⟩,xs,u⟩,xa⟩
  by_cases v : y ∈ b.high f
  · exact ⟨_, ⟨⟨ys,v⟩,ys,hy⟩,ya⟩
  obtain ⟨z,⟨zh,zl⟩,m⟩ := b.mix x y hf u v
  have zs := h m xs ys
  exact ⟨z,⟨⟨zs,zh⟩,zs,zl⟩,m.hit.symm ▸ xa.trans Set.subset_union_left⟩

private lemma exact_possible (H a : Set ι) (h : a ⊆ H) :
    b.Possible a (b.within H) := by
  classical
  intro ha
  let w : Ray ι := fun i => if i ∈ a then 1 else 0
  have e : hit w = a := by ext i; by_cases g : i ∈ a <;> simp [w,hit,g]
  obtain ⟨x,hx,-⟩ := b.sample w (by rwa [e])
  have : b.charge x = a := hx.trans e
  exact ⟨x,this.le.trans h,this.ge⟩

open Run
variable {k : Type} [CommRing k] {E : Space k}

/-- Colors: permitted simplices, tagged with active and muted sets
(muted implies active, except in empty simplex). -/
structure Colors (E : Space k) where
  pool : Listello E
  act {n : ℕ} (x : Sig E n) : Set b.J
  mute {n : ℕ} (x : Sig E n) : Set b.J
  pair {n : ℕ} (x : Sig E n) :
    mute x ⊆ act x ∨ (mute x = Set.univ ∧ act x = ∅)

namespace Colors
variable {b} (c : b.Colors E)

def room (S Z : Set b.J) : Listello E :=
  fun n => {x | x ∈ c.pool n ∧ c.act x ⊆ S ∧ Z ⊆ c.mute x}

/-- Ask that active have consistent signs and omit some vertex,
and outside s (if nonempty) be touched by one muted ray. -/
def hall : Menu E ι :=
  fun s n => {x | x ∈ c.pool n ∧ b.Pitch (c.act x) ∧
    ((sᶜ).Nonempty → ∃ j ∈ c.mute x, sᶜ ⊆ b.charge j)}

lemma bare {n} {x : Sig E n} (h : x ∈ c.pool n) (a : c.act x = ∅) (m : c.mute x = Set.univ)
    [Nonempty ι] (s) : x ∈ c.hall s n := by
  refine ⟨h,by rw [a]; exact ⟨fun _ _ => .inl (Set.empty_subset _),
    Classical.ofNonempty,fun _ hx => hx.elim⟩,fun hs => ?_⟩
  obtain ⟨j,-,hj⟩ := b.exact_possible _ _ le_rfl hs
  exact ⟨j,m.ge trivial,hj⟩

def Resonant := ∀ S Z, b.Pitch S → Z ⊆ S → Solid (c.room S Z)

private def wing (s : Set ι) (S : Set b.J) : Listello E :=
  fun n => {x | x ∈ c.hall s n ∧ c.act x ⊆ S}

private lemma wing_inter (s : Set ι) (S T : Set b.J) :
    c.wing s S ⊓ c.wing s T = c.wing s (S ∩ T) := by
  ext n x
  exact ⟨fun h => ⟨h.1.1, Set.subset_inter h.1.2 h.2.2⟩,
    fun h => ⟨⟨h.1,h.2.trans Set.inter_subset_left⟩,h.1,h.2.trans Set.inter_subset_right⟩⟩

private lemma leaf (r : c.Resonant) {S s} (p : b.Possible sᶜ S)
    (h : b.Pitch S) : Solid (c.wing s S) := by
  let L := {Z : Set b.J // Z ⊆ S ∧ b.Possible sᶜ Z}
  have e : c.wing s S = ⨆ z : L, c.room S z.val := by
    ext n x
    simp only [iSup_apply,Set.iSup_eq_iUnion,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨pool,-,m⟩,a⟩
      rcases c.pair x with u | ⟨u,-⟩
      · exact ⟨⟨_,u.trans a,m⟩,pool,a,le_rfl⟩
      · exact ⟨⟨_,le_rfl,p⟩,pool,a,u.symm ▸ Set.subset_univ _⟩
    · rintro ⟨⟨Z,_,q⟩,pool,a,m⟩
      obtain ⟨t,i,v⟩ := h
      refine ⟨⟨pool, ⟨t.sub a,i,fun _ hx => v _ (a hx)⟩,fun hs => ?_⟩,a⟩
      obtain ⟨j,u,y⟩ := q hs
      exact ⟨j,m u,y⟩
  rw [e]
  refine solid_iSup _ (fun z => r _ _ h z.prop.1) ?_
  rintro ⟨z,u,q⟩ ⟨y,v,-⟩
  have : b.Possible sᶜ (z ∪ y) := by
    intro hs; obtain ⟨j,x,a⟩ := q hs; exact ⟨j,.inl x,a⟩
  refine ⟨⟨_,Set.union_subset u v,this⟩,?_⟩
  ext n x
  simp [room]
  tauto

private lemma wing_void {S T s} (h : ¬ b.Possible sᶜ S) :
    c.wing s S ≤ c.wing s T := by
  rintro n x ⟨g,a⟩
  rcases c.pair x with u|⟨-,u⟩
  · refine (h fun hs => ?_).elim
    obtain ⟨j,v,w⟩ := g.2.2 hs
    exact ⟨j,a (u v),w⟩
  · exact ⟨g,u.symm ▸ Set.empty_subset _⟩

private lemma wing_union {S s f} (hf : f ∈ F) :
    c.wing s S = c.wing s (S ∩ b.high f) ⊔ c.wing s (S ∩ b.low f) := by
  ext n x
  constructor
  · rintro ⟨g,a⟩
    exact (g.2.1.1 f hf).imp (fun h => ⟨g,Set.subset_inter a h⟩) (fun h => ⟨g,Set.subset_inter a h⟩)
  · rintro (⟨g,a⟩ | ⟨g,a⟩) <;> exact ⟨g,a.trans Set.inter_subset_left⟩

private lemma zone_inter {S T} (p : b.Zone S) (q : b.Zone T) : b.Zone (S ∩ T) :=
  fun _ _ _ m hx hy => ⟨p m hx.1 hy.1,q m hx.2 hy.2⟩

private lemma wing_solid (r : c.Resonant) (s : Set ι) (i : ι) (S : Set b.J)
    (no : ∀ x ∈ S, i ∉ b.charge x)
    (z : b.Zone S) (p : b.Possible sᶜ S) : Solid (c.wing s S) := by
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    by_cases t : b.Tone S
    · exact c.leaf r p ⟨t,i,no⟩
    obtain ⟨f,hf,x,y⟩ : ∃ f ∈ F, ¬ S ⊆ b.high f ∧ ¬ S ⊆ b.low f := by
      simpa only [Tone,not_forall,not_or,exists_prop] using t
    let U := S ∩ b.high f
    let V := S ∩ b.low f
    have u : U ⊂ S := ⟨Set.inter_subset_left,fun g => x (g.trans Set.inter_subset_right)⟩
    have v : V ⊂ S := ⟨Set.inter_subset_left,fun g => y (g.trans Set.inter_subset_right)⟩
    have uz : b.Zone U := zone_inter z fun _ _ _ m => m.hi f hf
    have vz : b.Zone V := zone_inter z fun _ _ _ m => m.lo f hf
    have sub T (h : T ⊂ S) := ih T h (fun x g => no x (h.1 g))
    rw [c.wing_union hf]
    by_cases pu : b.Possible sᶜ U
    · by_cases pv : b.Possible sᶜ V
      · apply (sub U u uz pu).union (sub V v vz pv)
        rw [wing_inter]
        exact sub _ (lt_of_le_of_lt Set.inter_subset_left u) (zone_inter uz vz)
          (b.split hf z pu pv)
      · rw [sup_eq_left.mpr (c.wing_void pv)]
        exact sub U u uz pu
    · rw [sup_eq_right.mpr (c.wing_void pu)]
      refine sub V v vz fun hs => ?_
      obtain ⟨j,a,hj⟩ := p hs
      rcases le_total 0 (f (b.val j)) with t|t
      · exact (pu fun _ => ⟨j,⟨a,t⟩,hj⟩).elim
      · exact ⟨j,⟨a,t⟩,hj⟩

lemma royal [Finite ι] (r : c.Resonant) : Royal c.hall where
  mono := by
    rintro s t e n x ⟨p,a,m⟩
    refine ⟨p,a,fun hs => ?_⟩
    obtain ⟨j,u,v⟩ := m (hs.mono (Set.compl_subset_compl.mpr e))
    exact ⟨j,u,(Set.compl_subset_compl.mpr e).trans v⟩
  solid {s} hs := by
    let L := {g : Set ι // g.Nonempty ∧ g ⊆ s}
    have e : c.hall s = ⨆ g : L, c.wing s (b.within g.valᶜ) := by
      ext n x
      simp only [iSup_apply,Set.iSup_eq_iUnion,Set.mem_iUnion]
      refine ⟨fun h => ?_,fun ⟨_,u,_⟩ => u⟩
      rcases c.pair x with m|⟨-,m⟩
      · obtain ⟨i,u⟩ := h.2.1.2
        have t : i ∈ s := by
          by_contra q
          obtain ⟨j,a,v⟩ := h.2.2 ⟨i,q⟩
          exact u j (m a) (v q)
        exact ⟨⟨{i},Set.singleton_nonempty _,Set.singleton_subset_iff.mpr t⟩,
          h,fun j a _ v e => u j a ((Set.mem_singleton_iff.mp e) ▸ v)⟩
      · exact ⟨⟨_,hs,le_rfl⟩, h,m.symm ▸ Set.empty_subset _⟩
    rw [e]
    apply solid_iSup
    · rintro ⟨g,⟨i,hi⟩,t⟩
      refine c.wing_solid r s i _ (fun x h u => h u hi) ?_
        (b.exact_possible _ _ (Set.compl_subset_compl.mpr t))
      exact fun _ _ _ m hx hy => show b.charge _ ⊆ _ from
        m.hit.symm ▸ Set.union_subset hx hy
    · rintro ⟨g,hg,p⟩ ⟨t,_,q⟩
      refine ⟨⟨_,hg.mono Set.subset_union_left, Set.union_subset p q⟩,?_⟩
      dsimp only
      rw [wing_inter, Set.compl_union]
      congr 1
      ext
      exact Set.subset_inter_iff.symm
