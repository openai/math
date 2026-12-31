module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Catch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail

/-!
# Paying with parcels: start of the Wake
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}

variable {F : Face} {L : Layout S} {A : Dock z F L} {B : Dock w F L}
    {η : Enh A.D B.D} (W : Wake H A B η)

variable {X Y : x.Spool} {X' Y' : y.Spool}

theorem Cover.free_pass (c : Cover g X X') (d : Cover g X Y') :
    y.Ws.stored.Supports ⊥ (c.pass d (aid _)) := by
  rw [Cover.pass_ratio]; exact c.free_ratio d

/-- Compared covers differ by a parcel at each cell. -/
abbrev Dock.cost (B : Dock w F L) (v) (c : Cover g X X') (d : Cover g X Y') :=
  B.parcel v (c.pass d (aid _))

variable [Db.Law] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools] [S.Pulls] [V.CI]

theorem Dock.Open.cost_inv (h : B.Open) (v) (c : Cover g X X') (d : Cover g X Y') :
    B.cost v c d ≫ B.cost v d c = 𝟙 _ := by
  rw [cost, cost, ← h.parcel_seq v ((c.free_pass d).mono bot_le) ((d.free_pass c).mono bot_le),
    ← Cover.pass_seq, Mor.aid_seq, Cover.pass_aid, h.parcel_id]

theorem Dock.Open.cost_iso (h : B.Open) (v) (c : Cover g X X') (d : Cover g X Y') :
    IsIso (B.cost v c d) :=
  ⟨_, h.cost_inv v c d, h.cost_inv v d c⟩

namespace Wake

variable [CertLaw]
omit [V.CI] [Db.Law] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools] [S.Pulls] in
include W in
theorem paid (c : Cover g X X') (d : Cover g Y Y')
    {f : x.Ws.arr X Y} (h : StoredHere L f) :
    StoredHere L (c.pass d f) := by
  obtain ⟨R, rfl⟩ := Bark.exists_left X
  obtain ⟨T, rfl⟩ := Bark.exists_left Y
  have e := W.cert_supports (H.cert_std R) (H.cert_std T) h
  rw [← Mor.seq_aid f, ← Mor.aid_seq (_ ≫ₐ _),
    c.pass_seq (H.k.cover R), (H.k.cover R).pass_seq (H.k.cover T)]
  exact ((c.free_pass _).mono bot_le).seq (e.seq (((H.k.cover T).free_pass d).mono bot_le))

variable [U.CI]

theorem road (v) (c : Cover g X X') : W.EnRoute v c (W.start v c) := by
  apply Classical.epsilon_spec
  obtain ⟨T, rfl⟩ := Bark.exists_left X
  let d := H.k.cover T
  refine ⟨(W.shove v T).hom ≫ B.cost (W.echo v) d c, ?_⟩
  intro R f h
  rw [← Category.assoc, W.shove_parcel v R T h, Category.assoc, Dock.cost,
    ← W.right.parcel_seq _ (W.paid _ _ h) ((d.free_pass c).mono bot_le),
    ← Cover.pass_seq, Mor.seq_aid]

theorem start_cost (v) (T : x.Bark) (c : Cover g T.left X') :
    W.start v c = (W.shove v T).hom ≫ B.cost (W.echo v) (H.k.cover T) c := by
  have h := W.road v c T _ (Stored.supports_aid ..)
  rwa [W.left.parcel_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

theorem start_shove (v) (T : x.Bark) :
    W.start v (H.k.cover T) = (W.shove v T).hom := by
  rw [W.start_cost v T, Dock.cost, Cover.pass_aid, W.right.parcel_id, Category.comp_id]

theorem start_paid (v) (c : Cover g X X') (d : Cover g Y Y')
    {f : x.Ws.arr X Y} (h : StoredHere L f) :
    η.h.map (A.parcel v f) ≫ W.start v d =
      W.start v c ≫ B.parcel (W.echo v) (c.pass d f) := by
  obtain ⟨T, rfl⟩ := Bark.exists_left X
  rw [W.road v d T f h, W.start_cost v T, Dock.cost, Category.assoc,
    ← W.right.parcel_seq _ (((H.k.cover T).free_pass c).mono bot_le) (W.paid c d h),
    ← Cover.pass_seq, Mor.aid_seq]

theorem trip {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {d : Cover g Y Y'}
    (pc : H.Cert p c) (qd : H.Cert q d)
    {u v : z.Y F L} {f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩}
    {k : w.Arrow F L ⟨W.echo u, X'⟩ ⟨W.echo v, Y'⟩} (t : W.Trades p q f k) :
    η.h.map (A.send f) ≫ W.start v d = W.start u c ≫ B.send k := by
  obtain ⟨R, rfl⟩ := Bark.exists_left X
  obtain ⟨T, rfl⟩ := Bark.exists_left Y
  obtain ⟨m, e, r⟩ := W.postbox (H.cert_std R) pc (.blank ..)
  obtain ⟨n, h, s⟩ := W.postbox qd (H.cert_std T) (.blank ..)
  have zz := W.shove_arrow R T
    (f :=  ((Parcel.blank L R.left).arrow u).seq (f.seq ((Parcel.blank L T.left).arrow v)))
    (k :=  (m.arrow _).seq (k.seq (n.arrow _)))
    (Bud.Trades.seq (r u) (Bud.Trades.seq t (s v)))
  rw [Parcel.blank_arr] at e h
  rw [W.left.send_seq, W.left.send_seq, W.left.blank, W.left.blank, Category.id_comp,
    Category.comp_id, W.right.send_seq, W.right.send_seq,
    W.right.realized _ m, W.right.realized _ n, ← e, ← h] at zz
  rw [W.start_cost u R, W.start_cost v T, ← Category.assoc, zz]
  simp only [Category.assoc]
  have inv := W.right.cost_inv (W.echo v) d (H.k.cover T)
  unfold Dock.cost at inv ⊢
  rw [inv, Category.comp_id]

theorem paying : W.Underway where
  iso v X X' c := by
    obtain ⟨T, rfl⟩ := Bark.exists_left X
    rw [W.start_cost v T]
    have := W.right.cost_iso (W.echo v) (H.k.cover T) c
    infer_instance
  core := W.start_shove
  passes := W.paid
  parcel := fun v => W.start_paid v
  issues := W.catches
  trades := fun p q t => W.trip p q t

end Wake

omit [Serre.Available] [Db.Law] [S.Pulls] [V.CI] in
theorem sheet [CertLaw] : WakeLaw where
  holds := fun W => W.paying

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

