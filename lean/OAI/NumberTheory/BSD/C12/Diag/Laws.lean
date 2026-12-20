module

public import OAI.NumberTheory.BSD.C12.Diag.Core
public import OAI.NumberTheory.BSD.C03.Form.Sub

/-!
# Interval diagram interface I

Core laws. Clients will usually work under `[OAI.NumberTheory.BSD.DiagramAPI]`.
See `Ops` (and further files) for operations deduced from these laws.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Deck.Screen
open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
open Filter
open scoped Topology

namespace Rep

/-- Degree equality hypothesis for push-pull of two witnessed cuts
along a good map. -/
def Balance {X Y : s.B.G.Obj} (r : s.Rep f X) (t : s.Rep f Y)
    (g : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut) (z : f.Zs I G) : Prop :=
  (r.form z).deg U + (t.form z).deg V =
    (r.form z).deg (U ⊓ g.comap V) + (t.form z).deg (g.map U ⊔ V)

end Rep

open Rep

variable (s f)

/-- Witness and good arrow calculus (except tensors). -/
class Rules : Prop where
  top {X} (r : s.Rep f X) : r.Witnesses ⊤ (fun _ _ => ⊤)
  bot {X} (r : s.Rep f X) : r.Witnesses ⊥ (fun _ _ => ⊥)
  prod {X Y} {r : s.Rep f X} {t : s.Rep f Y} {U V c d} :
    r.Witnesses U c → t.Witnesses V d →
    (r.prod t).Witnesses (U.prod V) (fun i z => (c i z).prod (d i z))
  pi {α : Type} [Finite α] {X : α → s.B.G.Obj} {r : ∀ j, s.Rep f (X j)}
      {U : ∀ j, (X j).Cut} {c : ∀ j, (r j).Cuts} :
    (∀ j, (r j).Witnesses (U j) (c j)) →
    (Rep.pi r).Witnesses (Cut.pi U) (fun i z => Cut.pi fun j => c j i z)
  /-- Recovery at one implies recovery everywhere, for synchronized families
  specializing to the specified generic cut at every rotation. -/
  witnesses_of_one {X} {r : s.Rep f X} {U : X.Cut} {c : r.Cuts} {b} (hr : r.Valid b)
      (sync : D.SyncPre s.rate f r.pose c)
      (rel : ∀ z, (r.link z).fiber.relCut (fun i => c i (z i)) U)
      (recovers : (r.link 1).Recover (fun i => c i 1) U) :
    r.Witnesses U c
  /-- Law scales at rotations. -/
  law {X} {r : s.Rep f X} {b} (hr : r.Valid b) (z : f.Zs I G) :
    (r.bundle z).law = (r.bundle 1).law.scale (z.lim s.u).freq
  price {X} {r : s.Rep f X} {U b} (h : r.Witness U) (hr : r.Valid b) (z : f.Zs I G) :
    (r.bundle z).price U = (z.lim s.u).freq * (r.bundle 1).price U
  /-- Witnesses closed under limits with price preserved. -/
  of_tendsto {X} {r : s.Rep f X} {b} (hr : r.Valid b) {u : ℕ → X.Cut} {U}
      (h : ∀ n, r.Witness (u n))
      (hu : Tendsto u atTop (𝓝 U))
      (good : (r.bundle 1).Good U)
      (hp : Tendsto (fun n => (r.bundle 1).price (u n)) atTop (𝓝 ((r.bundle 1).price U))) :
    r.Witness U

  /-- Obvious morphisms are good: an ambient bundle map descends at every
  parameter to an actual bundle map of representatives, targeting the proposed
  limit map at each rotation. -/
  obvious {X Y} {r : s.Rep f X} {t : s.Rep f Y} {g}
      (a : ∀ i, r.amb i ⟶ᵦ t.amb i) (k : ∀ i z, r.val i z ⟶ᵦ t.val i z)
      (desc : ∀ i z, (r.pose i z).fiber.Desc (t.pose i z).fiber (a i).fiber (k i z).fiber)
      (rel : ∀ z, (r.link z).fiber.relHom (t.link z).fiber (fun i => (k i (z i)).fiber) g) :
    r.Good t g
  comp {X Y Z} {r : s.Rep f X} {t : s.Rep f Y} {u : s.Rep f Z} {g k} :
    t.Good u g → r.Good t k → r.Good u (g.comp k)
  add {X Y} {r : s.Rep f X} {t : s.Rep f Y} {g k} :
    r.Good t g → r.Good t k → r.Good t (g + k)
  /-- Joint equality case. -/
  pushPull {X Y} {r : s.Rep f X} {t : s.Rep f Y} {g U V}
      (hg : r.Good t g) (hU : r.Witness U) (hV : t.Witness V)
      (hb : ∀ z, r.Balance t g U V z) :
    r.Witness (U ⊓ g.comap V) ∧ t.Witness (g.map U ⊔ V)
  pushPull_one {X Y} {r : s.Rep f X} {t : s.Rep f Y} {g U V b c}
      (hg : r.Good t g) (hU : r.Witness U) (hV : t.Witness V)
      (hr : r.Valid b) (ht : t.Valid c)
      (hb : r.Balance t g U V 1) :
    r.Witness (U ⊓ g.comap V) ∧ t.Witness (g.map U ⊔ V)
  /-- Witnessed cuts themselves become diagrams. -/
  exists_sub {X} {r : s.Rep f X} {U} (h : r.Witness U) :
    ∃ t : s.Rep f U.sub, t.Embeds r U.incl ∧ ∀ {b}, r.Valid b → t.Valid b
  exists_quot {X} {r : s.Rep f X} {U} (h : r.Witness U) :
    ∃ t : s.Rep f U.quot, r.Projects t U.proj ∧ ∀ {b}, r.Valid b → t.Valid b

namespace Rep.Witnesses
export Rules (top bot prod pi)
end Rep.Witnesses

namespace Rep.Valid
export Rules (witnesses_of_one law)
end Rep.Valid

namespace Rep.Witness
export Rules (price of_tendsto)
export Rules (exists_sub exists_quot)
end Rep.Witness

namespace Rep.Good
export Rules (obvious comp add pushPull pushPull_one)
end Rep.Good

/-! ## Basic consequences -/

variable {s f} {X Y Z W : s.B.G.Obj}
variable {r : s.Rep f X} {t : s.Rep f Y} {v : s.Rep f Z} {u : s.Rep f W}
variable {g : X ⟶ₒ Y} {e : X ≅ₒ Y}
variable {b : I → ℝ}

namespace Rep

theorem GoodIso.form (h : r.GoodIso t e) (z) :
    (r.form z).transport e = t.form z :=
  Form.transport_eq_iff.mpr ⟨h.hom.integral z, h.inv.integral z⟩

theorem GoodIso.symm (h : r.GoodIso t e) : t.GoodIso r e.symm :=
  ⟨h.inv, by rw [Iso.symm_symm]; exact h.hom⟩

theorem GoodIso.ofLeftInverse (p : Y ⟶ₒ X) (hp : Function.LeftInverse p e)
    (h : r.Good t e.hom) (g : t.Good r p) : r.GoodIso t e := by
  have h' : e.symm.hom = p := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (e.symm_apply_apply x).trans (hp x).symm
  exact ⟨h, h' ▸ g⟩

theorem Witness.form_good {U} (h : r.Witness U) (z) : (r.form z).Good U :=
  (Bundle.form_good ..).mpr (h.bundle_good z)

variable [s.Rules f]

namespace Witness

theorem top (r : s.Rep f X) : r.Witness ⊤ := (Witnesses.top r).witness

theorem bot (r : s.Rep f X) : r.Witness ⊥ := (Witnesses.bot r).witness

theorem prod {U V} (h : r.Witness U) (k : t.Witness V) :
    (r.prod t).Witness (U.prod V) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, k⟩ := k
  exact (h.prod k).witness

theorem pi {α : Type} [Finite α] {Y : α → s.B.G.Obj} {m : ∀ j, s.Rep f (Y j)}
    {U : ∀ j, (Y j).Cut} (h : ∀ j, (m j).Witness (U j)) :
    (Rep.pi m).Witness (Cut.pi U) := by
  choose c hc using h
  exact (Witnesses.pi hc).witness

theorem form_price {U} (h : r.Witness U) (hr : r.Valid b) (z : f.Zs I G) :
    (r.form z).price U = (z.lim s.u).freq * (r.form 1).price U := by
  unfold form
  rw [Bundle.form_price, Bundle.form_price, h.price hr]

end Witness

theorem Valid.mass (hr : r.Valid b) (z : f.Zs I G) :
    (r.bundle z).mass = (z.lim s.u).freq * (r.bundle 1).mass := by
  rw [← Bundle.price_top, ← Bundle.price_top]
  exact (Witness.top r).price hr z

theorem Valid.form_mass (hr : r.Valid b) (z : f.Zs I G) :
    (r.form z).mass = (z.lim s.u).freq * (r.form 1).mass := by
  unfold form
  rw [Bundle.form_mass, Bundle.form_mass, hr.mass]

/-! ### Arrow calculus -/

namespace Good

section
variable (r t)

theorem id : r.Good r X.id :=
  obvious (fun _ => Bundle.id _) (fun _ _ => Bundle.id _)
    (fun _ _ => Pose.Desc.id _) (fun z => (r.link z).fiber.rel_id)

theorem zero : r.Good t 0 :=
  obvious 0 0 (fun _ _ => Pose.Desc.zero ..)
    (fun z => (r.link z).fiber.rel_zero (t.link z).fiber)

omit [s.Rules f] in
private theorem desc_scalar (i) (z) (a : Kalg) : (r.pose i z).fiber.Desc (r.pose i z).fiber
    (D.k.G.map _ a) (D.k.G.map _ a) := by
  intro x y h
  unfold Pose.Coin at h ⊢
  rw [D.k.G.comm_apply, D.k.G.comm_apply, h]

theorem scalar (a : Kalg) : r.Good r (s.k.G.map X a) :=
  obvious (fun _ => D.k.map _ a) (fun _ _ => D.k.map _ a)
    (fun i z => desc_scalar r i z a)
    (fun z => s.linear.G.rel_scalar (r.link z).fiber a)

theorem fst : (r.prod t).Good r (X.fst Y) :=
  obvious (fun i => Bundle.fst (r.amb i) (t.amb i))
    (fun i z => Bundle.fst (r.val i z) (t.val i z))
    (fun i z => Pose.Desc.fst (r.pose i z).fiber (t.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_fst (t.link z).fiber)

theorem snd : (r.prod t).Good t (X.snd Y) :=
  obvious (fun i => Bundle.snd (r.amb i) (t.amb i))
    (fun i z => Bundle.snd (r.val i z) (t.val i z))
    (fun i z => Pose.Desc.snd (r.pose i z).fiber (t.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_snd (t.link z).fiber)

theorem inl : r.Good (r.prod t) (X.inl Y) :=
  obvious (fun i => Bundle.inl (r.amb i) (t.amb i))
    (fun i z => Bundle.inl (r.val i z) (t.val i z))
    (fun i z => Pose.Desc.inl (r.pose i z).fiber (t.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_inl (t.link z).fiber)

theorem inr : t.Good (r.prod t) (X.inr Y) :=
  obvious (fun i => Bundle.inr (r.amb i) (t.amb i))
    (fun i z => Bundle.inr (r.val i z) (t.val i z))
    (fun i z => Pose.Desc.inr (r.pose i z).fiber (t.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_inr (t.link z).fiber)

end

theorem neg (hg : r.Good t g) : r.Good t (-g) := by
  have h : -g = (s.k.G.map Y (-1)).comp g := by
    rw [map_neg, map_one]
    rfl
  exact h ▸ (scalar t (-1)).comp hg

theorem sub {k} (hg : r.Good t g) (hk : r.Good t k) : r.Good t (g - k) := by
  rw [sub_eq_add_neg]
  exact hg.add hk.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X ⟶ₒ Y} (h : ∀ i ∈ s, r.Good t (f i)) :
    r.Good t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero ..
  | @insert a s h' ih =>
    rw [Finset.sum_insert h']
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {g' : X ⟶ₒ Z} (h : r.Good t g) (k : r.Good v g') :
    r.Good (t.prod v) (g.prod g') := by
  have e : g.prod g' = (Y.inl Z).comp g + (Y.inr Z).comp g' := by
    ext x; exact Prod.ext (add_zero (g x)).symm (zero_add _).symm
  exact e ▸ ((inl t v).comp h).add ((inr t v).comp k)

theorem desc {g' : Z ⟶ₒ Y} (h : r.Good t g) (k : v.Good t g') :
    (r.prod v).Good t (g.desc g') :=
  (h.comp (fst r v)).add (k.comp (snd r v))

theorem prodMap {g' : Z ⟶ₒ W} (h : r.Good t g) (k : v.Good u g') :
    (r.prod v).Good (t.prod u) (g.prodMap g') :=
  (h.comp (fst r v)).prod (k.comp (snd r v))

end Good

namespace GoodIso

theorem refl (r : s.Rep f X) : r.GoodIso r (.refl X) :=
  (goodIso_refl_iff ..).mpr ⟨.id r, .id r⟩

theorem trans {i : Y ≅ₒ Z} (h : r.GoodIso t e) (k : t.GoodIso v i) :
    r.GoodIso v (e.trans i) where
  hom := k.hom.comp h.hom
  inv := by rw [Iso.symm_trans]; exact h.inv.comp k.inv

theorem prod {i : Z ≅ₒ W} (h : r.GoodIso t e) (k : v.GoodIso u i) :
    (r.prod v).GoodIso (t.prod u) (e.prod i) :=
  ofLeftInverse _
    (fun x => Prod.ext (e.symm_apply_apply x.1) (i.symm_apply_apply x.2))
    (h.hom.prodMap k.hom) (h.inv.prodMap k.inv)

theorem obvious
    (a : ∀ i, r.amb i ≅ᵦ t.amb i) (k : ∀ i z, r.val i z ≅ᵦ t.val i z)
    (desc : ∀ i z, (r.pose i z).fiber.DescIso (t.pose i z).fiber (a i).fiber (k i z).fiber)
    (rel : ∀ z, (r.link z).fiber.relIso (t.link z).fiber (fun i => (k i (z i)).fiber) e) :
    r.GoodIso t e where
  hom := Good.obvious (fun i => (a i).hom) (fun i z => (k i z).hom)
    (fun i z => (desc i z).hom) (fun z => (rel z).hom)
  inv := Good.obvious (fun i => (a i).symm.hom) (fun i z => (k i z).symm.hom)
    (fun i z => (desc i z).inv) (fun z => (rel z).symm.hom)

end GoodIso

theorem goodIso_rebase (r : s.Rep f X) (e : X ≅ₒ Y) : r.GoodIso (r.rebase e) e :=
  GoodIso.obvious (fun i => .refl (r.amb i)) (fun i z => .refl (r.val i z))
    (fun i z => Pose.DescIso.refl (r.pose i z).fiber)
    (fun z => (r.link z).fiber.rel_relink e)

section Pi

variable {α : Type} [Finite α] {A B : α → s.B.G.Obj}
variable (m : ∀ j, s.Rep f (A j)) (n : ∀ j, s.Rep f (B j))

namespace Good

theorem eval (j : α) : (Rep.pi m).Good (m j) (eval A j) :=
  obvious
    (fun i => Bundle.eval (fun a => (m a).amb i) j)
    (fun i z => Bundle.eval (fun a => (m a).val i z) j)
    (fun i z => Pose.Desc.eval (fun a => ((m a).pose i z).fiber) j)
    (fun z => ShaFiniteness.Stage.Transport.Link.rel_eval (fun a => ((m a).link z).fiber) j)

theorem single [DecidableEq α] (j : α) : (m j).Good (Rep.pi m) (single A j) :=
  obvious
    (fun i => Bundle.single (fun a => (m a).amb i) j)
    (fun i z => Bundle.single (fun a => (m a).val i z) j)
    (fun i z => Pose.Desc.single (fun a => ((m a).pose i z).fiber) j)
    (fun z => ShaFiniteness.Stage.Transport.Link.rel_single (fun a => ((m a).link z).fiber) j)

variable {m n}

theorem of_eval {k : X ⟶ₒ s.B.G.pi A} (h : ∀ j, r.Good (m j) ((Obj.eval A j).comp k)) :
    r.Good (Rep.pi m) k := by
  classical
  cases nonempty_fintype α
  have eq : ∑ j, (Obj.single A j).comp ((Obj.eval A j).comp k) = k := by
    ext x; rw [Hom.sum_apply]; exact sum_single (k x)
  rw [← eq]
  exact sum (fun j _ => (single m j).comp (h j))

theorem of_single [DecidableEq α] {k : s.B.G.pi A ⟶ₒ X}
    (h : ∀ j, (m j).Good r (k.comp (Obj.single A j))) :
    (Rep.pi m).Good r k := by
  cases nonempty_fintype α
  have eq : ∑ j, (k.comp (Obj.single A j)).comp (Obj.eval A j) = k := by
    ext x; rw [Hom.sum_apply]
    exact (map_sum k _ _).symm.trans (congrArg k (sum_single x))
  rw [← eq]
  exact sum (fun j _ => (h j).comp (eval m j))

theorem pi {k : ∀ j, X ⟶ₒ A j} (h : ∀ j, r.Good (m j) (k j)) :
    r.Good (Rep.pi m) (Hom.pi k) :=
  of_eval h

theorem descPi {k : ∀ j, A j ⟶ₒ X} (h : ∀ j, (m j).Good r (k j)) :
    (Rep.pi m).Good r (Hom.descPi k) := by
  cases nonempty_fintype α
  rw [Hom.descPi_eq]
  exact sum (fun j _ => (h j).comp (eval m j))

theorem piMap {k : ∀ j, A j ⟶ₒ B j} (h : ∀ j, (m j).Good (n j) (k j)) :
    (Rep.pi m).Good (Rep.pi n) (Hom.piMap k) :=
  pi (fun j => (h j).comp (eval m j))

end Good

theorem GoodIso.pi {e : ∀ j, A j ≅ₒ B j} {m : ∀ j, s.Rep f (A j)} {n : ∀ j, s.Rep f (B j)}
    (h : ∀ j, (m j).GoodIso (n j) (e j)) :
    (Rep.pi m).GoodIso (Rep.pi n) (Iso.pi e) :=
  ofLeftInverse _ (fun x => funext fun j => (e j).symm_apply_apply (x j))
    (Good.piMap (fun j => (h j).hom)) (Good.piMap (fun j => (h j).inv))

end Pi

end Rep
end OAI.NumberTheory.BSD.Deck.Screen
