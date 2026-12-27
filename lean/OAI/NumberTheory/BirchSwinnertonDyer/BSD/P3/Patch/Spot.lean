module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Spotlight comparison

Reveals coordinates at joint windows (typically one or two active axes)
at the cost of shifting in the spectator axes. No agreement of choices
across different sets of active axes is required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

open QSlot

variable {D : Type*} [Category* D] [Abelian D] {N : Net I T}
variable {F G H : T ⥤ C ⥤ D}
variable {ps qs : List (Cut T)} {is : List I}

/-- Live for a list of axes. -/
abbrev Net.Live (N : Net I T) (is : List I) (F : T ⥤ C ⥤ D) (ps) :=
  QSlot.Live F (is.map N.c) ps

lemma Net.Live.axis (p : N.Live is F ps) {i} (hi : i ∈ is) :
    QSlot.Live F [N.c i] ps :=
  .single (p _ (List.mem_map_of_mem hi))

lemma Net.live_iff : N.Live is F ps ↔ ∀ i ∈ is, QSlot.Live F [N.c i] ps :=
  ⟨fun p _ => p.axis, fun h a ha => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact h i hi _ (by simp)⟩

/-- Window compatibility of a `TowerSat`. -/
def Skylight.Lit (u : Skylight N F) (v : Skylight N G)
    {d : T} (f : TowerSat F G (is.map N.c) d) : Prop :=
  ∀ ⦃ps⦄ (p : N.Live is F ps) (q : N.Live is G ps) (i : I)
    (pi : Live F [N.c i] ps) (qi : Live G [N.c i] ps) (x),
  (f.slot p q).prepend (u.act i pi x) = (f.slot p q).append (v.act i qi x)

variable [Finite I]

/-- A spotlight comparison with a common index shape and spectator shift.
It suffices to require one round trip: this gives detection wherever the
spectator shift is regular. -/
structure Spotlight (u : Skylight N F) (v : Skylight N G) (s : Type)
    [Fintype s] (is : List I) where
  k : I → ℕ
  free (i) : i ∈ is → k i = 0
  forward : s → TowerSat G F (is.map N.c) (N.cost k)
  reverse : s → TowerSat F G (is.map N.c) (N.cost k)
  forward_lit (a) : v.Lit u (forward a)
  reverse_lit (a) : u.Lit v (reverse a)
  round :
    ∑ a, (forward a).comp (reverse a) =
      (TowerSat.id G _).relax (add_nonneg (N.cost k).2 (N.cost k).2)

namespace Spotlight

variable {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] (w : Spotlight u v s is)
variable (p : N.Live is F ps) (q : N.Live is G ps)

abbrev cost : Cut T := N.cost w.k

abbrev out (p : N.Live is F ps) (q : N.Live is G ps) (a : s) :
    Sat (QSlot G ps) (QSlot F ps) w.cost :=
  (w.forward a).slot q p

abbrev back (p : N.Live is F ps) (q : N.Live is G ps) (a : s) :
    Sat (QSlot F ps) (QSlot G ps) w.cost :=
  (w.reverse a).slot p q

theorem out_back :
    ∑ a, (w.out p q a).comp (w.back p q a) =
      (Sat.id _).relax (add_nonneg w.cost.2 w.cost.2) := by
  have h := congrArg (fun f => f.slot q q) w.round
  simpa only [TowerSat.slot_sum, TowerSat.slot_comp _ _ q p q] using! h

theorem act_out (i : I) (pi : Live F [N.c i] ps) (qi : Live G [N.c i] ps) (x a) :
    (w.out p q a).prepend (v.act i qi x) = (w.out p q a).append (u.act i pi x) :=
  w.forward_lit a q p i qi pi x

theorem act_back (i : I) (pi : Live F [N.c i] ps) (qi : Live G [N.c i] ps) (x a) :
    (w.back p q a).prepend (u.act i pi x) = (w.back p q a).append (v.act i qi x) :=
  w.reverse_lit a p q i pi qi x

theorem descend_out (hp : Restr F ps qs) (hq : Restr G ps qs) (a) :
    (w.out p q a).descend hq hp = w.out (p.res hp) (q.res hq) a :=
  TowerSat.descend ..

theorem descend_back (hp : Restr F ps qs) (hq : Restr G ps qs) (a) :
    (w.back p q a).descend hp hq = w.back (p.res hp) (q.res hq) a :=
  TowerSat.descend ..

theorem reg_cost (H : T ⥤ C ⥤ D)
    (h : ∀ i ∉ is, QSlot.Reg H (N.c i)) :
    QSlot.Reg H w.cost := by
  let := Fintype.ofFinite I
  rw [cost, Net.cost_eq,Net.subcost]
  refine Finset.sum_induction _ (QSlot.Reg H) (fun _ _ => QSlot.Reg.add) (QSlot.reg_zero H) ?_
  intro i _
  by_cases hi : i ∈ is
  · rw [w.free i hi, zero_nsmul]
    exact QSlot.reg_zero H
  · exact (h i hi).nsmul _

/-- Detection by spotlight when spectator shifts are regular. -/
theorem separates (h : ∀ i ∉ is, QSlot.Reg (QSlot G ps) (N.c i)) :
    Sat.Separates (w.out p q) :=
  Sat.separates_of_back _ _ _ ((w.reg_cost _ h).add (w.reg_cost _ h)) (w.out_back p q)

end Spotlight

namespace Skylight.Lit

variable {u : Skylight N F} {v : Skylight N G} {w : Skylight N H}
variable {d e : T} {f : TowerSat F G (is.map N.c) d}

omit [Finite I]

theorem relax (hf : u.Lit v f) (h : d ≤ e) :
    u.Lit v (f.relax h) :=
  fun _ p q i pi qi x => congrArg (fun g => g.relax h) (hf p q i pi qi x)

/-- To check litness, it suffices to check the standard boxes. -/
theorem of_levels (h : ∀ i n
      (p : N.Live is F (level ((i :: is).map N.c) n)) (q : N.Live is G _)
      (pi qi x),
      (f.slot p q).prepend (u.act i pi x) =
      (f.slot p q).append (v.act i qi x)) :
    u.Lit v f := by
  intro ps p q i pi qi x
  have p' : N.Live (i :: is) F ps := Net.live_iff.mpr fun _ hj =>
    (List.mem_cons.mp hj).elim (fun he => he ▸ pi) p.axis
  have q' : N.Live (i :: is) G ps := Net.live_iff.mpr fun _ hj =>
    (List.mem_cons.mp hj).elim (fun he => he ▸ qi) q.axis
  obtain ⟨n, hp, hq⟩ := p'.exists_common_level q'
  have lp : N.Live (i :: is) F _ := Live.level _ _ n
  have lq : N.Live (i :: is) G _ := Live.level _ _ n
  have hi : i ∈ i :: is := List.mem_cons_self
  have sub : is.map N.c ⊆ (i :: is).map N.c := by simp
  have lp0 := lp.subset sub
  have lq0 := lq.subset sub
  apply Sat.ext
  intro a b e
  have ha := congrArg (fun g => g.app a b e) (h i n lp0 lq0 (lp.axis hi) (lq.axis hi) x)
  have hu := NatTrans.congr_app (TowerEnd.res_slot (u.op i x) _ _ (lp.axis hi) hp) a
  have hv := NatTrans.congr_app (TowerEnd.res_slot (v.op i x) _ _ (lq.axis hi) hq) b
  simp only [NatTrans.comp_app] at hu hv
  simp only [Sat.prepend_app, Sat.append_app, Skylight.act, RingHom.comp_apply] at ha ⊢
  rw [← cancel_epi ((QSlot.res F _ _ hp).app a), ← Category.assoc, hu,
    Category.assoc, f.res_slot lp0 lq0 hp hq, f.res_slot_assoc lp0 lq0 hp hq, hv,
    ← Category.assoc, ha, Category.assoc]

theorem comp {g : TowerSat G H (is.map N.c) e} (hf : u.Lit v f) (hg : v.Lit w g) :
    u.Lit w (f.comp g) := by
  apply of_levels
  intro i n p r pi ri x
  have q' : N.Live (i :: is) G _ := Live.level _ _ n
  have q := q'.subset (show is.map N.c ⊆ (i :: is).map N.c by simp)
  have qi := q'.axis (List.mem_cons_self (a := i))
  rw [TowerSat.slot_comp f g p q r]
  apply Sat.ext
  intro a b h
  have h' : a + d + e ≤ b := (add_assoc ..).le.trans h
  have ha := congrArg (fun f => f.app a _ le_rfl) (hf p q i pi qi x)
  have hb := congrArg (fun g => g.app _ _ h') (hg q r i qi ri x)
  simp only [Sat.prepend_app, Sat.append_app, Sat.comp_app'] at *
  rw [← Category.assoc, ha, Category.assoc, hb, Category.assoc]

end Skylight.Lit

namespace Spotlight

variable {u : Skylight N F} {v : Skylight N G} {z : Skylight N H}
variable {s t : Type} [Fintype s] [Fintype t]
variable (w : Spotlight u v s is) (e : Spotlight v z t is)

lemma out_back_app (p : N.Live is F ps) (q : N.Live is G ps)
    {x y z : T} (h : x + w.cost.val ≤ y) (h' : y + w.cost.val ≤ z) :
    ∑ a, (w.out p q a).app _ _ h ≫ (w.back p q a).app _ _ h' =
      (QSlot G ps).map (homOfLE (((le_add_of_nonneg_right w.cost.2).trans h).trans
        ((le_add_of_nonneg_right w.cost.2).trans h'))) := by
  simpa only [Sat.sum_app, Sat.comp_app _ _ h h'] using! congrArg
    (fun f => f.app x z ((add_assoc ..).ge.trans ((add_le_add_left h _).trans h'))) (w.out_back p q)

def reindex (e : s ≃ t) : Spotlight u v t is where
  k := w.k
  free := w.free
  forward a := w.forward (e.symm a)
  reverse a := w.reverse (e.symm a)
  forward_lit _ := w.forward_lit _
  reverse_lit _ := w.reverse_lit _
  round := (e.symm.sum_comp (fun a => (w.forward a).comp (w.reverse a))).trans w.round

def trans : Spotlight u z (s × t) is where
  k := w.k + e.k
  free i hi := by simp [w.free i hi, e.free i hi]
  forward a := ((e.forward a.2).comp (w.forward a.1)).relax (by simp [Net.cost_add,add_comm])
  reverse a := ((w.reverse a.1).comp (e.reverse a.2)).relax (by simp [Net.cost_add])
  forward_lit _ := ((e.forward_lit _).comp (w.forward_lit _)).relax _
  reverse_lit _ := ((w.reverse_lit _).comp (e.reverse_lit _)).relax _
  round := by
    apply TowerSat.ext
    intro n
    let p := Live.level F (is.map N.c) n
    let q := Live.level G (is.map N.c) n
    let r := Live.level H (is.map N.c) n
    simp only [TowerSat.atLevel, TowerSat.slot_sum]
    simp_rw [TowerSat.slot_comp _ _ r p r, TowerSat.slot_relax,
      TowerSat.slot_comp _ _ r q p, TowerSat.slot_comp _ _ p q r]
    apply Sat.ext
    intro x y hy
    let v := x + e.cost.val
    let m := v + w.cost.val
    let z := m + w.cost.val
    have a : x + e.cost.val ≤ v := le_rfl
    have b : v + w.cost.val ≤ m := le_rfl
    have c : m + w.cost.val ≤ z := le_rfl
    have ab : x + (N.cost (w.k + e.k)).val ≤ m := by
      rw [add_comm w.k,Net.cost_add]; exact (add_assoc ..).ge
    have cd : m + (N.cost (w.k + e.k)).val ≤ y := by
      apply le_trans _ hy
      rw [add_comm w.k, Net.cost_add, ← add_assoc]
      exact add_le_add_left (add_assoc x e.cost.val w.cost.val).le _
    have d : z + e.cost.val ≤ y := by
      rw [Net.cost_add] at cd
      exact (add_assoc ..).le.trans cd
    rw [Sat.sum_app, Fintype.sum_prod_type_right]
    simp only [Sat.comp_app _ _ ab cd, Sat.relax_app, Sat.comp_app _ _ a b, Sat.comp_app _ _ c d]
    have hz : v ≤ z := (le_add_of_nonneg_right w.cost.2).trans
      (le_add_of_nonneg_right w.cost.2)
    refine Eq.trans ?_ (e.out_back_app q r a ((add_le_add_left hz _).trans d))
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp]
    have he := w.out_back_app p q b c
    unfold out back at he
    rw [he, Sat.pre]

end Spotlight
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
