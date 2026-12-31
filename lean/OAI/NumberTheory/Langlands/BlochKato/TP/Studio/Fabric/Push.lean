module

import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.OpDelta

/-!
# Pushforward of principal parts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R : Type} [Ring R]

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D}
variable {K K' L L' M M' : Set D} {a b d e f g r : D}

theorem Op.Relay.pre_apply {v : F.Op F K r} (h : v.Relay a)
    (df : d ≤ f) (fe : f+r ≤ e) (de : d+a ≤ e) (x : F.slot K d) :
    (v.map fe).f ((F.up K df).f x) =
      (F.up K ((le_add_of_nonneg_right h.nonneg).trans de)).f x :=
  congrArg (fun m => DC.Hom.f m x) (h.pre df fe de)

theorem Op.Relay.post_apply {v : F.Op F K r} (h : v.Relay a)
    (df : d+r ≤ f) (fe : f ≤ e) (de : d+a ≤ e) (x : F.slot K d) :
    (F.up K fe).f ((v.map df).f x) =
      (F.up K ((le_add_of_nonneg_right h.nonneg).trans de)).f x :=
  congrArg (fun m => DC.Hom.f m x) (h.post df fe de)

theorem Monic.by_relay (h : F.Monic K b) (a0 : 0 ≤ a) {v : F.Op F K (b-a)}
    (r : v.Relay b) : F.Monic K a := by
  refine ⟨a0, ?_⟩
  intro d x y e
  apply h.inj_add (d-a)
  have eq : d+(b-a) ≤ d-a+b := le_of_eq (by abel)
  rw [← r.pre_apply (sub_le_self d a0) eq le_rfl, ← r.pre_apply (sub_le_self d a0) eq le_rfl, e]

/-- Divisibility of principal parts. Both cuts are regular on K,
and b is a multiple of a there (the guard condition). -/
structure Div (F : Fabric R D) (K L M : Set D) (a b : D) : Prop where
  pa : F.Pierce K L a
  pb : F.Pierce K M b
  guard : F.Guard L b

namespace Div

variable (p : F.Div K L M a b)

def ratio (p : F.Div K L M a b) : F.Op F K (b-a) :=
  p.pa.monic.relay (by rw [p.pa.ins]; exact p.guard)

theorem relay : p.ratio.Relay b := p.pa.monic.relay_ok _

private theorem descend (de : d+(b-a) ≤ e) :
    ∃ g : F.slot L d ⟶d F.slot M e,
    ∀ x, g.f ((F.res p.pa.sub d).f x) =
      (F.res p.pb.sub e).f ((p.ratio.map de).f x) := by
  apply Hom.exists_descHom (F.res p.pa.sub d) (F.res_surj _ _)
    ((F.res p.pb.sub e).comp (p.ratio.map de))
  intro x hx
  obtain ⟨x,rfl⟩ := ((p.pa.ses (sub_add_cancel d a)).ex x).mp hx
  have h : d-a+b ≤ e := by rwa [show d-a+b = d+(b-a) by abel]
  rw [Hom.comp_f, LinearMap.comp_apply, p.relay.pre_apply _ _ h, F.res_up]
  exact (F.guard_mem p.pb.mem p.pb.nonneg).zero _ h _

/-- Push principal parts on a to principal parts on b. -/
@[no_expose] def map (p : F.Div K L M a b) (de : d+(b-a) ≤ e) :
    F.slot L d ⟶d F.slot M e :=
  (p.descend de).choose

theorem map_res (de : d+(b-a) ≤ e) (x) :
    (p.map de).f ((F.res p.pa.sub d).f x) =
      (F.res p.pb.sub e).f ((p.ratio.map de).f x) :=
  (p.descend de).choose_spec x

abbrev push (p : F.Div K L M a b) (d) : F.slot L (d+a) ⟶d F.slot M (d+b) :=
  p.map (le_of_eq (by abel))

theorem delta (da : d+a = f) (eb : e+b = g)
    (fg : f+(b-a) ≤ g) (de : d ≤ e)
    {i j : ℤ} (ij : i+1 = j) (x) :
    F.delta K M e g i j ((p.map fg).H i x) =
      (F.up K de).H j (F.delta K L d f i j x) := by
  subst f g
  refine (p.pa.add d).nat ij (p.pb.add e) _ (p.ratio.map fg) _ ?_ (fun y => (p.map_res fg y).symm) x
  intro y
  rw [F.up_up, p.relay.pre_apply _ _ (add_le_add_left de b)]

theorem delta_push {i j : ℤ} (ij : i+1 = j) (x) :
    F.delta K M d (d+b) i j ((p.push d).H i x) = F.delta K L d (d+a) i j x := by
  unfold push
  rw [p.delta rfl rfl _ le_rfl ij]
  rw [show F.up K (le_refl d) = DC.id _ by ext; exact F.up_self ..]
  simp

theorem up (de : d+(b-a) ≤ e) (fg : f+(b-a) ≤ g)
    (df : d ≤ f) (eg : e ≤ g) (x) :
    (p.map fg).f ((F.up L df).f x) =
      (F.up M eg).f ((p.map de).f x) := by
  obtain ⟨x,rfl⟩ := F.res_surj p.pa.sub _ x
  rw [← F.res_up, p.map_res, p.ratio.map_up _ eg de, F.res_up, p.map_res]

theorem cut_ratio (q : F.Div K' L' M' a b) (h : K ⊆ K') :
    p.ratio.cut h = q.ratio :=
  q.pa.monic.pay_inj q.relay.cost (by simp)
    ((p.relay.cut h).pay.trans q.relay.pay.symm)

theorem cut (q : F.Div K' L' M' a b)
    (hK : K ⊆ K') (hL : L ⊆ L') (hM : M ⊆ M')
    (de : d+(b-a) ≤ e) (x) :
    (q.map de).f ((F.res hL d).f x) = (F.res hM e).f ((p.map de).f x) := by
  obtain ⟨x,rfl⟩ := F.res_surj p.pa.sub _ x
  rw [p.map_res, show (F.res hL d).f ((F.res p.pa.sub d).f x) =
    (F.res q.pa.sub d).f ((F.res hK d).f x) from
      To.delta_sq (F.to_res p.pa.sub d) (F.to_res hL d) (F.to_res hK d) (F.to_res q.pa.sub d) _]
  rw [q.map_res, ← p.cut_ratio q hK, p.ratio.cut_res_apply]
  exact To.delta_sq (F.to_res hK e) (F.to_res q.pb.sub e) (F.to_res p.pb.sub e) (F.to_res hM e) _

private theorem ab_order (de : d+(b-a) ≤ e) : d+b ≤ e+a :=
  sub_le_iff_le_add.mp (by rwa [add_sub_assoc])

theorem op_bridge {N : Set D} (q : G.Div K L M a b)
    (fk : F.Covers K N) (gk : G.Covers K N)
    (fl : F.Covers N L) (fm : F.Covers N M)
    (gl : G.Covers N L) (gm : G.Covers N M)
    (gd : ∀ d (x : G.slot N d),
      (G.up N (le_add_of_nonneg_right q.pa.nonneg : d ≤ d+a)).f x = 0 →
      (gm.map d).f x = 0)
    (w : F.Op G N r)
    (de : d+(b-a) ≤ e) (fg : f+(b-a) ≤ g) (df : d+r ≤ f) (eg : e+r ≤ g)
    (x : F.slot L d) :
    (q.map fg).f (((w.restrict gl).map df).f x) =
      ((w.restrict gm).map eg).f ((p.map de).f x) := by
  have square {F₀ : Fabric R D} {d e} (de : d+(b-a) ≤ e)
      (p : F₀.Div K L M a b) (fk : F₀.Covers K N)
      (fl : F₀.Covers N L) (fm : F₀.Covers N M) (x : F₀.slot N d) :
      (p.map de).f ((fl.map d).f x) =
        (fm.map e).f (((p.ratio.restrict fk).map de).f x) := by
    obtain ⟨x,rfl⟩ := fk.surj d x
    rw [fk.map_trans, Op.restrict_map_apply, fk.map_trans]
    exact p.map_res _ _

  obtain ⟨x,rfl⟩ := fl.surj d x
  rw [square de p fk fl fm, w.restrict_map_apply, square fg q gk gl gm, w.restrict_map_apply,
    ← sub_eq_zero, ← map_sub]
  apply gd
  have ee : e ≤ e+a := le_add_of_nonneg_right p.pa.nonneg
  have ee' : e+a+r ≤ g+a := by
    rw [add_right_comm]
    exact add_le_add_left eg a
  rw [map_sub, sub_eq_zero,
    (q.relay.restrict gk).post_apply _ _ (ab_order fg),
    ← w.map_up ee _ eg ee',
    (p.relay.restrict fk).post_apply _ ee (ab_order de)]
  exact (w.map_up _ _ _ _ _).symm

theorem op_base (q : G.Div K L M a b) (w : F.Op G K r)
    (de : d+(b-a) ≤ e) (fg : f+(b-a) ≤ g) (df : d+r ≤ f) (eg : e+r ≤ g)
    (x : F.slot L d) :
    (q.map fg).f (((w.cut q.pa.sub).map df).f x) =
      ((w.cut q.pb.sub).map eg).f ((p.map de).f x) := by
  apply p.op_bridge q (Covers.refl _ _) (Covers.refl _ _)
    (F.covers_subset p.pa.sub) (F.covers_subset p.pb.sub)
    (G.covers_subset q.pa.sub) (G.covers_subset q.pb.sub)
  intro z y h
  rw [q.pa.monic.inj_add _ (h.trans (map_zero _).symm), map_zero]

private theorem cover_double {N : Set D}
    (h : K ⊆ N) (g : F.Guard N b) : F.Covers (insert (b+b) K) N := by
  intro d
  rw [F.den_insert (add_nonneg g.nonneg g.nonneg)]
  apply sup_le _ (F.den_subset h d)
  rw [← sub_sub]
  exact (F.mono (sub_le_self _ g.nonneg)).trans (by simpa using g.le (d-b))

include p

theorem doubleL : F.Covers (insert (b+b) K) L :=
  cover_double p.pa.sub p.guard

theorem doubleM : F.Covers (insert (b+b) K) M :=
  cover_double p.pb.sub (F.guard_mem p.pb.mem p.pb.nonneg)

private theorem double_test_add (d) (x : F.slot (insert (b+b) K) d)
    (h : (F.up _ (le_add_of_nonneg_right p.pb.nonneg : d ≤ d+b)).f x = 0) :
    (p.doubleM.map d).f x = 0 := by
  obtain ⟨x,rfl⟩ := F.res_surj (Set.subset_insert _ K) d x
  change (p.doubleM.map d).f (((F.covers_subset (Set.subset_insert _ K)).map d).f x) = 0
  rw [Covers.map_trans]
  change (F.res p.pb.sub d).f x = 0
  rw [← F.res_up] at h
  obtain ⟨y,hy⟩ := (F.exact_cut K (add_nonneg p.pb.nonneg p.pb.nonneg) (d+b) _).mp h
  have hb : d+b-(b+b)+b = d := by abel
  apply ((p.pb.ses hb).ex x).mpr
  refine ⟨y, p.pb.monic.inj_add d ?_⟩
  rw [F.up_up]
  exact hy

private theorem double_test (d) (x : F.slot (insert (b+b) K) d)
    (h : (F.up _ (le_add_of_nonneg_right p.pa.nonneg : d ≤ d+a)).f x = 0) :
    (p.doubleM.map d).f x = 0 := by
  apply p.double_test_add
  have k : d+a+(b-a) ≤ d+b := le_of_eq (by abel)
  rw [← (p.relay.cut (Set.subset_insert (b+b) K)).pre_apply
      (le_add_of_nonneg_right p.pa.nonneg) k le_rfl, h, map_zero]

/-- Commutation with operators extending to twice the target cut. -/
theorem op (q : G.Div K L M a b) (w : F.Op G (insert (b+b) K) r)
    (de : d+(b-a) ≤ e) (fg : f+(b-a) ≤ g) (df : d+r ≤ f) (eg : e+r ≤ g)
    (x : F.slot L d) :
    (q.map fg).f (((w.restrict q.doubleL).map df).f x) =
      ((w.restrict q.doubleM).map eg).f ((p.map de).f x) :=
  p.op_bridge q (F.covers_subset (Set.subset_insert _ _))
    (G.covers_subset (Set.subset_insert _ _))
    p.doubleL p.doubleM q.doubleL q.doubleM q.double_test w de fg df eg x

end Div
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
