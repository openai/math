module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.Best

/-!
## Changes of reference acting on global sensors

We present each sensor widely enough to encompass all exceptional
source blocks. We check that extension commutes with moving by a
change of reference, so this gives a well-defined action. We prove
the scaling, finitary approximation and free orbit properties.

Finally we prove the key enlargement property: if a sensor has
presentation avoiding the blocks moved by g, and g takes the reference
sensor to a bigger one, it takes the given sensor to a bigger one as
well. We can arrange avoidance on countably many blocks by composing
with ordinary permutations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

open _root_.CategoryTheory CategoryTheory
open scoped Classical

namespace BSD.P2.SensorAtlas
open SharedCat Colors _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Frame

variable {A : SensorAtlas} {ι κ : Type} {g h : A.C.G}

def Follows (g : A.C.G) (m n : A.Plan ι) : Prop :=
  ∀ i, g.val (m.pos i) = n.pos i

structure Sends (g : A.C.G) (m n : A.Plan ι) : Prop where
  follows : Follows g m n
  good : Good g.val m.X n.X

variable {m n n' : A.Plan ι}

theorem Follows.inv (p : Follows g m n) : Follows g⁻¹ n m := by
  intro i
  rw [← p i]
  exact g.val.symm_apply_apply _

namespace Sends

theorem unique (p : Sends g m n) (q : Sends g m n') : n = n' :=
  Plan.ext fun i => (p.follows i).symm.trans (q.follows i)

theorem inv (p : Sends g m n) : Sends g⁻¹ n m := ⟨p.follows.inv,p.good.inv⟩

theorem one (m : A.Plan ι) : Sends 1 m m := ⟨fun _ => rfl,Good.one _⟩

theorem mul (p : Sends g n n') (q : Sends h m n) : Sends (g*h) m n' :=
  ⟨fun i => (congrArg g.val (q.follows i)).trans (p.follows i),p.good.mul q.good⟩

theorem of_good (m : A.Plan ι) {Y} (p : Good g.val m.X Y) : ∃ n, Sends g m n := by
  refine ⟨⟨Y, m.pos.trans g.val.toEmbedding, ?_⟩, fun _ => rfl,p⟩
  ext x
  obtain ⟨x,rfl⟩ := g.val.surjective x
  rw [mem_axes,p.axes_iff]
  constructor
  · rintro ⟨i,e⟩
    cases g.val.injective (show g.val (m.pos i) = _ from e)
    exact m.hit _
  · intro hx
    obtain ⟨i,rfl⟩ := m.covers hx
    exact ⟨i,rfl⟩

theorem enlarge {X Y} (p : Good g.val X Y) (hs : X ⊆ m.X) : ∃ n, Sends g m n :=
  let ⟨_,q⟩ := p.enlarge hs
  of_good m q

/-- Once a plan can be sent, so can any extension of the source. -/
theorem larger (p : Sends g m n) {m' : A.Plan κ} (hs : m.X ⊆ m'.X) :
    ∃ n', Sends g m' n' :=
  enlarge p.good hs

theorem of_follows (q : Follows g m n) (h : ∃ n', Sends g m n') :
    Sends g m n := by
  obtain ⟨n',p⟩ := h
  cases Plan.ext fun i => (q i).symm.trans (p.follows i)
  exact p

theorem of_ordinary {γ : A.C.Γ} (q : Follows (A.C.ordinary γ) m n) :
    Sends (A.C.ordinary γ) m n :=
  of_follows q (enlarge (ordinary_good γ) (Finset.empty_subset _))

end Sends

abbrev Frame.atPlan (F : A.Frame) (n : A.Plan F.I) := n.frame F.pole

variable {F E : A.Frame} {r : A.Plan F.I} {s : A.Plan E.I}

theorem positions (k : F.Fits E) (p : Follows g F.plan r) (q : Follows g E.plan s)
    (i) : s.pos (k.emb i) = r.pos i := by
  rw [← p,← q,k.pos]

theorem fits_move (k : F.Fits E) (p : Follows g F.plan r) (q : Follows g E.plan s) :
    (F.atPlan r).Fits (E.atPlan s) :=
  ⟨_,positions k p q,k.le⟩

theorem cyl_move (k : F.Fits E) (p : Follows g F.plan r) (q : Follows g E.plan s) :
    (fits_move k p q).cyl = k.cyl :=
  (fits_move k p q).cyl_as k.emb (positions k p q) k.le

theorem copy_follows {c x y} (h : Copy g.val c x y) :
    Follows g (A.block (c,x)).plan (A.block (c,y)).plan := h

theorem le_move (h : F ≤ E) (p : Sends g F.plan r) (q : Sends g E.plan s) :
    F.atPlan r ≤ E.atPlan s := by
  refine ⟨fits_move h.fits p.follows q.follows,?_⟩
  rintro ⟨c,y⟩ hy hn
  obtain ⟨x,hx,k⟩ := p.good.bwd hn
  exact fits_move (h.extra ((q.good.copy_iff k).mp hy) hx) (copy_follows k) q.follows

theorem copy_cyl {c x y} (cp : Copy g.val c x y)
    (k : (A.block (c,x)).Fits E) (k' : (A.block (c,y)).Fits (E.atPlan s))
    (q : Follows g E.plan s) :
    k'.cyl (token (c,y)) = k.cyl (token (c,x)) := by
  rw [k'.cyl_as k.emb (positions k (copy_follows cp) q) k.le]
  rfl

theorem widen_move_le (h : F ≤ E) (p : Sends g F.plan r) (q : Sends g E.plan s) (z) :
    widen h z ≤ widen (le_move h p q) z := by
  refine le_widen (F := F.atPlan r) (E := E.atPlan s) (le_move h p q) ?_ ?_
  · exact (widen_le h z).trans
      (congrFun (cyl_move h.fits p.follows q.follows) z).ge
  rintro ⟨c,y⟩ hy hn
  obtain ⟨x,hx,k⟩ := p.good.bwd hn
  have hx' := (q.good.copy_iff k).mp hy
  exact (widen_le_extra h z hx' hx).trans
    (copy_cyl k (h.extra hx' hx) ((le_move h p q).extra hy hn) q.follows).ge

theorem widen_move (h : F ≤ E) (p : Sends g F.plan r) (q : Sends g E.plan s) (z) :
    widen (le_move h p q) z = widen h z :=
  le_antisymm (widen_move_le (le_move h p q) p.inv q.inv z) (widen_move_le h p q z)

theorem put_widen_move (h : F ≤ E) (p : Sends g F.plan r) (q : Sends g E.plan s)
    {z} (hz : F.Sensor z) :
    (E.atPlan s).put (widen (E := E) h z) = (F.atPlan r).put z := by
  rw [← widen_move h p q]
  exact put_widen (le_move h p q) hz

/-! Action via a total functional relation. -/

section

def Rel (g : A.C.G) (x y : A.S) : Prop :=
  ∃ (F : A.Frame) (n : A.Plan F.I), Sends g F.plan n ∧
    ∃ z, F.Sensor z ∧ F.put z = x ∧ (F.atPlan n).put z = y

variable {x y u v : A.S}

theorem Rel.mono (a : Rel g x u) (b : Rel g y v) (hxy : x ≤ y) : u ≤ v := by
  obtain ⟨F,r,p,x,hx,rfl,rfl⟩ := a
  obtain ⟨E,s,q,y,hy,rfl,rfl⟩ := b
  obtain ⟨K,i,j⟩ := exists_ge_ge F E
  obtain ⟨t,l⟩ := p.larger (m' := K.plan) i.fits.subset
  rw [← put_widen i hx,← put_widen j hy,
    K.put_le (widen_sensor i hx) (widen_sensor j hy)] at hxy
  rw [← put_widen_move i p l hx,← put_widen_move j q l hy]
  exact (K.atPlan t).put_mono hxy

theorem ready (x : A.S) (h g : A.C.G) :
    ∃ (F : A.Frame) (r s : A.Plan F.I),
      Sends h F.plan r ∧ Sends g r s ∧ F.Has x := by
  obtain ⟨X,Y,Z,p,q⟩ := align g h
  obtain ⟨E,hE⟩ := exists_put x
  obtain ⟨F,i,-,e⟩ := enlarge (F := E) (Finset.subset_union_left (s₁ := E.X) (s₂ := X))
  have hx : X ⊆ F.X := by rw [e]; exact Finset.subset_union_right
  obtain ⟨r,l⟩ := Sends.enlarge (m := F.plan) q hx
  obtain ⟨s,m⟩ := Sends.enlarge p (q.mono l.good hx)
  exact ⟨F,r,s,l,m,Frame.Has.mono hE i⟩

theorem total (g : A.C.G) (x : A.S) : ∃ y, Rel g x y := by
  obtain ⟨F,r,_,p,-,z,hz,rfl⟩ := ready x g g
  exact ⟨_,F,r,p,z,hz,rfl,rfl⟩

def act (g : A.C.G) (x : A.S) := (total g x).choose

theorem rel_act (g : A.C.G) (x : A.S) : Rel g x (act g x) := (total g x).choose_spec

theorem act_mono (g : A.C.G) : Monotone (act g) :=
  fun x y => (rel_act g x).mono (rel_act g y)

theorem Rel.eq (h : Rel g x y) : act g x = y :=
  le_antisymm ((rel_act g x).mono h le_rfl) (h.mono (rel_act g x) le_rfl)

end

theorem Frame.act_put (F : A.Frame) {r : A.Plan F.I} (p : Sends g F.plan r)
    {x} (hx : F.Sensor x) :
    act g (F.put x) = (F.atPlan r).put x :=
  Rel.eq ⟨F,r,p,x,hx,rfl,rfl⟩

theorem Sends.act_put [Finite ι] (p : Sends g m n) (D : ι → Pole)
    {x} (hx : A.Sensor D x) :
    act g ((m.frame D).put x) = (n.frame D).put x :=
  (m.frame D).act_put p hx

theorem act_one (x : A.S) : act 1 x = x := by
  obtain ⟨F,x,hx,rfl⟩ := exists_put x
  exact F.act_put (Sends.one _) hx

theorem act_mul (g h : A.C.G) (x) : act (g*h) x = act g (act h x) := by
  obtain ⟨F,r,s,p,q,x,hx,rfl⟩ := ready x h g
  rw [F.act_put (q.mul p) hx,F.act_put p hx]
  exact ((F.atPlan r).act_put q hx).symm

def iso (g : A.C.G) : A.S ≃o A.S where
  toFun := act g
  invFun := act g⁻¹
  left_inv _ := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv _ := by rw [← act_mul,mul_inv_cancel,act_one]
  map_rel_iff' := by
    intro x y
    change act g x ≤ act g y ↔ x ≤ y
    refine ⟨?_,fun h => act_mono g h⟩
    intro h
    have h := act_mono g⁻¹ h
    rwa [← act_mul,← act_mul,inv_mul_cancel,act_one,act_one] at h

theorem sends_cover (g : A.C.G) (D : Set A.S) (hD : D.Finite) :
    ∃ (F : A.Frame) (r : A.Plan F.I), Sends g F.plan r ∧ ∀ x ∈ D, F.Has x := by
  obtain ⟨E,r,_,p,_⟩ := ready A.O g g
  obtain ⟨F,i,h⟩ := cover D hD E
  obtain ⟨s,q⟩ := p.larger (m' := F.plan) i.fits.subset
  exact ⟨F,s,q,h⟩

def scale (g : A.C.G) := A.v (act g A.O)

theorem ratio (p : Sends g F.plan r) {x} (hx : F.Has x) :
    A.v (act g x) = A.mass F.X / A.mass r.X * A.v x := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [F.act_put p hz,F.v_put hz,(F.atPlan r).v_put hz]
  change size z / A.mass r.X = _
  rw [div_mul_div_comm, mul_comm (A.mass r.X),mul_div_mul_left _ _ (A.mass_pos _).ne']

theorem v_act (g : A.C.G) (x) : A.v (act g x) = scale g * A.v x := by
  obtain ⟨F,r,p,h⟩ := sends_cover g {A.O,x} (by simp)
  rw [scale,ratio p (h x (by simp)),ratio p (h A.O (by simp)),v_O,mul_one]

theorem scale_pos (g : A.C.G) : 0 < scale g := by
  obtain ⟨F,r,p,h⟩ := sends_cover g {A.O} (by simp)
  rw [scale,ratio p (h A.O (by simp)),v_O,mul_one]
  exact div_pos (A.mass_pos _) (A.mass_pos _)

theorem ordinary_O (γ : A.C.Γ) : act (A.C.ordinary γ) A.O = A.O :=
  A.empty.act_put (r := A.empty.plan) (Sends.of_ordinary (fun i => Empty.elim i))
    (IsSensor.top _)

/-- Imitation of commutators by finitary permutations. -/
theorem approx (g h : A.C.G) (D : Set A.S) (hD : D.Finite) :
    let c := (h*g)⁻¹ * (g*h)
    ∃ k ∈ A.C.finitary, scale k = scale c ∧ Set.EqOn (act k) (act c) D := by
  intro c
  obtain ⟨F,r,p,w⟩ := sends_cover c _ (hD.insert A.O)
  obtain ⟨k,hk,u,e⟩ := imitate c (defect_comm g h) p.good
  have q : Sends k F.plan r :=
    ⟨fun i => (e (mem_axes.mpr (F.plan.hit i))).trans (p.follows i),u⟩
  have eq : Set.EqOn (act k) (act c) (insert A.O D) := by
    intro x hy
    obtain ⟨x,hx,rfl⟩ := w x hy
    rw [F.act_put q hx,F.act_put p hx]
  exact ⟨k,hk, congrArg A.v (eq (Set.mem_insert _ _)), eq.mono (Set.subset_insert _ _)⟩

variable {T : Set A.Block}

/-- Transport between two free axis placements. -/
theorem Plan.can_send (m n : A.Plan ι) (hT : Room T)
    (hm : Away m.X T) (hn : Away n.X T) :
    ∃ g ∈ allowed T, Sends g m n :=
  let ⟨g,hg,p,e⟩ := m.place hT n hm hn
  ⟨g,hg,e,p⟩

theorem orbit (hT : Room T) {x} (hy : Free T x) (hv : A.v x ≠ 0) :
    ∃ g ∈ allowed T, act g A.O = x := by
  obtain ⟨F,hF,⟨x,hx,rfl⟩,_⟩ := rich_common hT hy hy
  have pos : 0 < size x := by
    refine (size_nonneg x).lt_of_ne (fun h => hv ?_)
    rw [F.v_put hx, ← h,zero_div]
  obtain ⟨r,hr,rt⟩ := fresh_plan hF.nonempty F.pole hx pos hT
  obtain ⟨g,hg,p⟩ := r.can_send F.plan hT hr hF.away
  exact ⟨g,hg,(congrArg (act g) rt.put.symm).trans (p.act_put _ hx)⟩

theorem Free.act {x} (hx₀ : Free T x) (hg : g ∈ allowed T) : Free T (act g x) := by
  obtain ⟨X,Y,hX,p⟩ := allowed_good hg
  obtain ⟨F,hF,hy⟩ := hx₀
  obtain ⟨K,i,-,e⟩ := enlarge (F := F) (Finset.subset_union_left (s₂ := X))
  obtain ⟨r,q⟩ := Sends.enlarge (m := K.plan) p (show X ⊆ K.X from
    by rw [e]; exact Finset.subset_union_right)
  have a : Away K.X T := by rw [e]; exact hF.union hX
  obtain ⟨x,hx,rfl⟩ := hy.mono i
  rw [K.act_put q hx]
  exact Frame.free (F := K.atPlan r) (q.good.away a hg) hx

/-! Enlargement. -/

theorem Sends.pair_left {l : A.Plan κ} (p : Sends g m n) (q : Follows g l l)
    (d : Disjoint l.X m.X) (e : Disjoint l.X n.X) :
    Sends g (l.pair m d) (l.pair n e) := by
  apply Sends.of_follows _ (p.larger (m' := l.pair m d) Finset.subset_union_right)
  rintro (i|i)
  · exact q i
  · exact p.follows i

theorem le_act_factor (hO : A.O ≤ act g A.O) (q : Follows g F.plan F.plan)
    (p : Sends g E.plan s)
    (d : Disjoint F.X E.X) (e : Disjoint F.X s.X)
    (a : A.empty ≤ E) (b : A.empty ≤ E.atPlan s)
    {x} (hx : F.Sensor x) :
    F.put x ≤ act g (F.put x) := by
  have hroot : root b ≤ root a := by
    refine ((E.atPlan s).put_le (root_sensor b) (root_sensor a)).mp ?_
    rw [put_root, ← E.act_put p (root_sensor a), put_root]
    exact hO
  let E' := E.atPlan s
  let K := F.pair E d
  let K' := F.pair E' e
  calc F.put x
    _ = K'.put (A.left F.pole E.pole x ⊓ A.right F.pole E.pole (root (F := E') b)) :=
      (put_pair_left (F := F) (E := E') e hx (rooted_root b)).symm
    _ ≤ K'.put (A.left F.pole E.pole x ⊓ A.right F.pole E.pole (root a)) :=
      K'.put_mono (inf_le_inf le_rfl (A.right_mono _ _ hroot))
    _ = act g (K.put (A.left F.pole E.pole x ⊓ A.right F.pole E.pole (root a))) :=
      (K.act_put (p.pair_left q d e)
        ((A.left_sensor _ _ hx).inf (A.right_sensor _ _ (root_sensor a)))).symm
    _ = _ := congrArg _ (put_pair_left d hx (rooted_root a))

theorem le_act_fixed (hO : A.O ≤ act g A.O) (hg : g ∈ allowed T)
    (hF : ↑F.X ⊆ T) {x} (hx : F.Sensor x) :
    F.put x ≤ act g (F.put x) := by
  obtain ⟨X,Y,away,p⟩ := allowed_good hg
  let K := A.onPatch X 0
  obtain ⟨s,r⟩ := Sends.of_good K.plan p
  have a : Away K.plan.X T := away
  have b := r.good.away a hg
  let E := K.plan.frame fun i => basePole A (K.pos i) ⊔ basePole A (s.pos i)
  have q : Follows g F.plan F.plan := by
    have fix (j : A.Axis) (h : j.1 ∈ T) : g.val j = j := by
      rcases j with ⟨⟨c,x⟩,i⟩
      exact hg h i
    exact fun i => fix _ (hF (F.plan.hit i))
  exact le_act_factor (F := F) (E := E) (s := s) hO q r
    (Finset.disjoint_left.mpr (fun _ hi hj => a hj (hF hi)))
    (Finset.disjoint_left.mpr (fun _ hi hj => b hj (hF hi)))
    (empty_le (fun _ => le_sup_left)) (empty_le (fun _ => le_sup_right)) hx

theorem support_blocks (D : Set A.S) (hD : D.Countable) :
    ∃ U : Set A.Block, U.Countable ∧
      ∀ g ∈ allowed U, A.O ≤ act g A.O → ∀ x ∈ D, x ≤ act g x := by
  choose F y h e using fun x : D => exists_put x.val
  have := hD.to_subtype
  refine ⟨_, Set.countable_iUnion (fun x => (F x).X.countable_toSet), ?_⟩
  intro g hg hO x hx
  have h' := le_act_fixed hO hg (fun _ hb => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hb⟩) (h ⟨x,hx⟩)
  rwa [e] at h'

theorem shift (hT : Room T) (hg : g ∈ allowed T) (hO : A.O ≤ act g A.O)
    (D : Set A.S) (hD : D.Countable) :
    ∃ f k : A.C.Γ, Respects f T ∧ Respects k T ∧
      ∀ x ∈ D, x ≤ act ((A.C.ordinary f)⁻¹ * (g * A.C.ordinary k)) x := by
  obtain ⟨U,c,h⟩ := support_blocks D hD
  obtain ⟨f,k,hf,hk,hfix⟩ := move hT g hg c
  have hO' : A.O ≤ act ((A.C.ordinary f)⁻¹ * (g * A.C.ordinary k)) A.O := by
    have h' : act (A.C.ordinary f) A.O ≤ act (g * A.C.ordinary k) A.O := by
      rwa [ordinary_O,act_mul,ordinary_O]
    have h'' := act_mono (A.C.ordinary f)⁻¹ h'
    rwa [← act_mul,inv_mul_cancel,act_one,← act_mul] at h''
  exact ⟨f,k,hf,hk,h _ hfix hO'⟩

end BSD.P2.SensorAtlas
end
end


noncomputable section
open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.SensorAtlas
open BSDSpec.Skylark
open Colors Patterns SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Frame

variable (A : SensorAtlas)

@[expose] public def action : Action A.v A.C.G where
  iso := iso
  scale := {
    toFun := scale
    map_one' := by rw [scale,act_one,v_O]
    map_mul' g h := by rw [scale,act_mul,v_act]; rfl
  }
  one := act_one
  mul := act_mul
  pos := scale_pos
  vol := v_act

public abbrev Model := Patterns.Model A.action

theorem reader_rule : Campaign.Rule A.v := by
  classical
  refine ⟨v_nn, fun D => ?_⟩
  obtain ⟨E,-,hE⟩ := cover D D.finite_toSet A.empty
  obtain ⟨F,p,hF⟩ := E.to_nonempty
  have lift (s : A.S) : ∃ x, F.Sensor x ∧ (s ∈ D → F.put x = s) := by
    by_cases hs : s ∈ D
    · obtain ⟨x,hx,e⟩ := (hE s hs).mono p
      exact ⟨x,hx,fun _ => e⟩
    exact ⟨⊤,IsSensor.top _,fun h => (hs h).elim⟩
  choose x hx he using lift
  refine ⟨fun P => (A.mass F.X)⁻¹ * size (P.inf x), ?_, ?_⟩
  · intro I O _ _ _ a b X Y _ prob y hp hn hi hk
    have h := (A.J.entropy F.pole).sectors x hx a b X Y prob y hp hn hi hk
    simpa only [← Finset.mul_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (A.mass_pos F.X).le)
  · intro P hl hP
    have both : F.Sensor (P.inf x) ∧ F.put (P.inf x) = P.inf' hP id := by
      induction hP using Finset.Nonempty.cons_induction with
      | singleton s =>
        rw [Finset.inf_singleton,Finset.inf'_singleton]
        exact ⟨hx s,he s (hl (by simp))⟩
      | cons s P _ hP ih =>
        obtain ⟨hs,e⟩ := ih (fun _ ht => hl (Finset.mem_cons.mpr (.inr ht)))
        rw [Finset.inf_cons,F.put_inf (hx s) hs,he s (hl (by simp)),e,Finset.inf'_cons hP]
        exact ⟨(hx s).inf hs,rfl⟩
    rw [← both.2,F.v_put both.1,div_eq_inv_mul]

/-- A Pareto-extreme symmetric law exists. -/
public theorem exists_best : ∃ d, A.action.withBot.Best d :=
  A.action.exists_best_withBot A.reader_rule
    A.C.finitary locally_finite approx

@[expose] public section

structure Reservation where
  T : Set A.Block
  room : Room T

def all : A.Reservation := ⟨∅,room_empty⟩

variable {A}

def Reservation.region (R : A.Reservation) : Region A.action where
  free := {x | Free R.T x}
  ref := A.O
  ref_mem := free_O R.T
  vol_ref := A.v_O
  directed := free_directed R.T
  inf := Free.inf
  allowed := allowed R.T
  ordinary := A.C.ordinary '' {γ | Respects γ R.T}
  orbit := orbit R.room
  stable hg hs := Free.act hs hg
  move := by
    intro g hg hO D hD
    obtain ⟨f,k,hf,hk,h⟩ := shift R.room hg hO D hD
    exact ⟨_,⟨_,hf,rfl⟩,_,⟨_,hk,rfl⟩,h⟩

theorem free_all (x : A.S) : x ∈ A.all.region.free :=
  free_empty x

theorem allowed_all (g : A.C.G) : g ∈ A.all.region.allowed :=
  fun _ _ h => h.elim

/-! Accessing fields on each frame. -/

open Probe Stone

namespace Frame

variable (F : A.Frame) (N : A.Model)

def alg (x : F.L) := N.alg (F.put x)

theorem calibrated : Calibrated F.readings N.q (F.alg N) (A.mass F.X)⁻¹ where
  nonneg := inv_nonneg.mpr (A.mass_pos _).le
  mono := N.mono.comp F.put_mono
  le _ := N.F.mono bot_le
  width {x} hx := by
    rw [← div_eq_inv_mul,← F.v_put hx]
    exact N.width _
  inf hx hy := by rw [alg,F.put_inf hx hy,N.inf]; rfl

end Frame

end
end BSD.P2.SensorAtlas

end
end OAI.NumberTheory.BirchSwinnertonDyer
