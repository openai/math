module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Blink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Carillon

/-!
# A leg column at all precisions

Produce an actual arithmetic column:
the de Rham column in the leg-slot Ward, after clearing denominators.
Indeed, the Ward column has a trace, lifting it to finite integral
coefficients with a sensor test at every precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P4.WX.Box.Film
open Log P2 Skip Pin Landing

variable {C : Context} {W : WX C} {i : W.α}
variable {x y : W.Box} {X Y : Dress C}
variable (r : x.Film i X) (s : y.Film i Y) (p : Nat.Primes)

abbrev highGlass := r.sees.push (Glass.towerPlus _ p)
abbrev lowGlass := wxFi p i r.sees.see

-- As for cells with a fixed representative, cancel from the
-- integral Viewer.
lemma bridge_exit :
    Viewer.Bridge (r.lowGlass p) (r.highGlass p).see ((x.exitFi p).stamp x.d)
      (Raw.baseChange (C.R.fi p).subtype) (𝟙 _) := by
  refine (bridge_wxFi p i r.sees.see).cancel_id (tight_skipFi p)
    (W.more_test (.towerIntPlus _ p) (Glass.towerIncPlus _ p) i) ?_
  have e : x.skipFi p ≫ₛ (x.exitFi p).stamp x.d =
      x.skip (.clear _) (Glass.towerPlus _ p) :=
    (x.same_exitFi p).stamp_seq _
  erw [e]
  exact r.sees.more_ray (Glass.towerPlus _ p)

abbrev rawPick (f : x.xsFi p ⟶ y.xsFi p) :
    bell p X.raw ⟶ bell p Y.raw :=
  Viewer.peer (r.lowGlass p) (s.lowGlass p) f

lemma peal_rawPick {f g}
    (e : here f ≫ₛ (y.exitFi p).stamp y.d = (x.exitFi p).stamp x.d ≫ₛ here g) :
    peal p (r.rawPick s p f) = (r.highGlass p).send (s.highGlass p) g :=
  (Viewer.Bridge.square_id (A := Raw.baseChange (C.R.fi p).subtype)
    (x := bell p X.raw) (x' := bell p Y.raw)
    (r.bridge_exit p) (s.bridge_exit p) e).symm

abbrev book {a} (e : beat x i p = a) :
    Album W i p a X.raw :=
  ⟨x,r.solid,r.sees.see,e⟩

lemma says_rawPick {n f}
    {g : (beat x i p).on i n ⟶ (beat y i p).on i n}
    (e : TracksFi (probe W i p n) r.solid s.solid f ((audio _).map g)) :
    ((r.book p rfl).tape n).Says ((s.book p rfl).tape n) g
      (rawFiMap p (op n) (r.rawPick s p f)) := by
  have h : Viewer.peer ((r.book p rfl).listen n) ((s.book p rfl).listen n)
      ((audio _).map g) = trialFiMap p n (r.rawPick s p f) :=
    Proj.Hom.ext_matrix (peer_sonar_tracksFi _ _ _ _ _ e)
  exact congrArg (reader (probe W i p n)).map h

lemma exists_rawPick
    {u v : W.Tray} {t : W.T}
    (r : (u.box t).Film i X) (s : (v.box t).Film i Y)
    {p : Nat.Primes} {g : u.slotF p ⟶ v.slotF p} {e}
    (tr : r.solid.TraceF s.solid g e) :
    ∃ f : bell p X.raw ⟶ bell p Y.raw,
      peal p f = (r.highGlass p).send (s.highGlass p) ((Γmap g).app t) ∧
      ∀ n, ((r.book p rfl).tape n).Says ((s.book p rfl).tape n)
        ((e i n).app _) (rawFiMap p (op n) f) := by
  obtain ⟨l,h,k⟩ := tr
  exact ⟨r.rawPick s p ((Γmap l).app t),
    r.peal_rawPick s p (square_iff.mpr (h t)),
    fun n => r.says_rawPick s p (k i n t)⟩

lemma send_nsmul_fin {g : x.secG (.towerPlus _ p) ⟶ y.secG (.towerPlus _ p)} (k : ℕ) :
    (r.highGlass p).send (s.highGlass p) (k • g) =
      k • (r.highGlass p).send (s.highGlass p) g :=
  Viewer.peer_nsmul (F := VP.eval i) _ _ k g

end BSD.P4.WX.Box.Film

namespace BSD.P4.Pin
open P2 SharedCat LegTwist WX Landing
open scoped ObjLinear

variable {C : Context} {W : WX C} {i : W.α}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ} {t : W.T}
variable (A : Primary) (p : Nat.Primes)
variable {X Y : Dress C}

/-- Cite both albums at any sensor address matching the slots. -/
structure Spot (W : WX C) (i : W.α) (p : Nat.Primes)
    (ps : List (Cut W.T)) (t : W.T)
    (qs : List (Cut (STw p W.I))) (z : STw p W.I) : Prop where
  cuts : (probe W i p 0).cuts W.dial ps = qs
  twist : (probe W i p 0).tw W.dial t = z

variable {qs : List (Cut (STw p W.I))} {z : STw p W.I}

variable {p} in
abbrev Spot.book {w} (e : Spot W i p ps t qs z)
    (r : ((W.shelf ps w).box t).Film i X) :
    Album W i p ⟨w i,qs,z⟩ X.raw :=
  r.book p (congrArg₂ (Beat.mk (w i)) e.cuts e.twist)

variable (hc : W.Chamber ps x a b τ)
variable (r : ((W.shelf ps 1).box t).Film i X)
variable (s : ((W.shelf ps (W.voice A x b)).box t).Film i Y)

abbrev gleam (d) :=
  (r.highGlass p).send (s.highGlass p) ((Γmap ((hc.ward.jet A p).col d)).app t)

lemma gleam_nsmul (d : A.dR p) (k : ℕ) :
    gleam A p hc r s (k • d) = k • gleam A p hc r s d := by
  rw [gleam, ← Log.Columns.colLinear_apply,map_nsmul, Γmap,
    Functor.map_nsmul,NatTrans.app_nsmul]
  exact r.send_nsmul_fin s p k

/-- Lift a multiple of the Ward column to an integral finite
arrow with sensor tests at every precision. -/
lemma spark (e : Spot W i p ps t qs z) (d : A.dR p) :
    ∃ v : ℕ, 0 < v ∧
      ∃ f : bell p X.raw ⟶ bell p Y.raw,
      peal p f = v • gleam A p hc r s d ∧
      ∀ n, ∃ u, Vapor.RepCol A a b τ b (v • d) u ∧
        ∃ k : (mic W i p n).Killed qs (legCut x (τ • Leg.strip hc.le)),
        ((e.book r).tape n).Says ((e.book s).tape n)
          (((mic W i p n).puff (A.printAt x b) none (by simp)
            k.moored_leg u).app z) (rawFiMap p (op n) f) := by
  obtain ⟨m,u,h⟩ := (Vapor.eventually_repCol A a b τ b d).exists
  refine ⟨_,pow_pos p.prop.pos m, ?_⟩
  obtain ⟨f,eq,k⟩ := r.exists_rawPick s (hc.trace_colRear .solo A p _ _ h)
  refine ⟨f, eq.trans (gleam_nsmul A p hc r s d _), fun n => ⟨_,h,?_⟩⟩
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨hc.killed _,k n⟩

end BSD.P4.Pin

namespace BSD.P3.Raw.Cabin
open P4 Pin P2 SharedCat LegTwist WX Local Landing

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}

abbrev Clasp (b : Cabin C) (D : Sheet C) (a : Spokes)
    (p : Nat.Primes) (ps : List (Cut b.W.T)) (t : b.W.T)
    (L : Cut Leg) (c : Ceiling) :=
  Spot b.W () p ps t (b.yoke a p L) (plain (b.chord p D a c))

abbrev locket (b : Cabin C) (a : Spokes) (w : Wrd Unit) (ps t) :=
  (b.W.shelf ps (fun _ => b.timbre a.root w)).box t

variable {p : Nat.Primes} {ps : List (Cut b.W.T)} {t : b.W.T}
variable {L : Cut Leg} {c : Ceiling} {X : Dress C} {w : Wrd Unit}

abbrev Clasp.cuff (e : b.Clasp D a p ps t L c)
    (r : (b.locket a w ps t).Film () X) :
    b.Cuff D a w p L c X.raw :=
  e.book r

lemma Clasp.clad (e : b.Clasp D a p ps t L c)
    (r : (b.locket a w ps t).Film () X) :
    Album.Clad X (e.cuff r) :=
  ⟨r.sees,rfl⟩

namespace Covers

/-- Address for the box with a band cut prepended. -/
lemma clasp_band (h : b.Covers D a) (p : Nat.Primes)
    (c : Ceiling) (w : Wrd Unit)
    (light : b.W.b.Light)
    {α β : ℝ} (l : α ≤ β) (τ : ℕ) :
    b.Clasp D a p
      ((τ • b.W.bandCut light (b.dock a) l) :: (h.lays w).box.ps)
      ((h.lays w).twist + b.W.pole (b.dock a) (b.cap0 c))
      (τ • Leg.strip l) c := by
  have e := h.addressE p w (b.cap0 c)
  refine ⟨congrArg₂ List.cons ?_ (congrArg Beat.cuts e), congrArg Beat.twist e⟩
  rw [map_nsmul, bandCut, tw_legCut]
  apply Subtype.ext
  exact (map_nsmul (oneLeg (b.dock a)) _ _).symm

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
