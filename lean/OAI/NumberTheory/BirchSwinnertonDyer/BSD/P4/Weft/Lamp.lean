module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Inlet

/-!
# Prefix readings of the arithmetic stars in the tail realization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open Rope Shore Log P5.Delta

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]

set_option maxHeartbeats 25000

structure Lamp (s : Setting) extends Static s where
  reads : ReadsSteps s

abbrev sea (s : Setting) := Restrict s.R s.S
abbrev rigging (s : Setting) := s.B.rrope s.hs s.hy
abbrev Cash (s : Setting) := Raw s.W.AQ
abbrev foot : ℝ := ((0 : ℤ) : ℝ)
lemma foot_eq : foot = 0 := Int.cast_zero

lemma rim_up : TrackUp rim where
  mono _ _ h := by unfold rim; exact_mod_cast (Nat.add_le_add_right h 1)
  high d := by
    obtain ⟨n, h⟩ := exists_nat_ge d
    exact ⟨n, h.trans (by simp [rim])⟩

variable (s : Setting) (T : Cash s ⥤ C) [T.Additive]

abbrev float : sea s ⥤ C := Inlet.tail T s.hp
abbrev fleet : Sys P₀ C := (rigging s).map (float s T)

lemma laws : (fleet s T).Laws := (s.B.rrope_laws s.hs s.hy).map (float s T)

lemma split : (fleet s T).Split :=
  fun _ _ h => Inlet.crest T s.hp (s.B.rrope_crest s.hs s.hy h)

namespace Lamp

variable {s} (b : Lamp s)

abbrev bill (s : Setting) := Wallet.bill s.W

abbrev source := b.rig.ledger.map (bill s)
abbrev glass := b.page.map (bill s)

abbrev plane := b.source.map T
abbrev sheet := b.glass.map T

abbrev flot (s : Setting) (a : Test P₀) := (rigging s).obj a
abbrev basin (s : Setting) (a : Test P₀) := (flot s a).band s.p

abbrev meridian (a : Test P₀) (n : ℕ) :
    Mark s.k ((basin s a).B foot (rim n)) :=
  rootMark b.glass (s.track.place a n)

abbrev look (a : Test P₀) (n) :
    (fleet s T).obj a ⟶ T.obj ((basin s a).B foot (rim n)) :=
  Inlet.port T s.hp (flot s a) foot_eq (rim n)

/-- The port, as a prefix reading. -/
def lens (a : Test P₀) (n) :
    (laws s T).toLaws.system.obj a ⟶ (b.plane T).star (s.track.place a n) :=
  look T a n

lemma square {a c : Test P₀} (f : a ⟶ c) {m n}
    (r : (b.plane T).admits (s.track.place a m) (s.track.place c n)) :
    b.lens T a m ≫ (b.plane T).step r = (laws s T).toLaws.system.map f ≫ b.lens T c n := by
  obtain ⟨lo,hi,e⟩ := b.reads (leOfHom f) r
  exact ((Inlet.map_port T s.hp foot_eq ((rigging s).arr (leOfHom f)) lo hi).trans
    (congrArg (fun x => look T a m ≫ T.map x) e)).symm

instance (a n) : IsSplitEpi (b.lens T a n) :=
  inferInstanceAs (IsSplitEpi (look T a n))

private lemma liftPorts (a) {Z} (g : ∀ n, Z ⟶ T.obj ((basin s a).B foot (rim n)))
    (h : ∀ m n, ∃ x, x ≫ look T a m = g m ∧ x ≫ look T a n = g n) :
    ∃ x, ∀ n, x ≫ look T a n = g n :=
  Inlet.lift T s.hp foot_eq rim_up (X := flot s a) g (fun n => by
    obtain ⟨x,hx,hx'⟩ := h n (n+1)
    unfold look at *
    rw [← hx', Category.assoc, Inlet.tr, hx])

def beacon : Beacon (b.plane T) s.track (laws s T).toLaws.system where
  span := rfl
  read := b.lens T
  square := b.square T
  detect {Z a g h} := Inlet.ext T s.hp foot_eq (X := flot s a) rim_up (x := g) (y := h)
  realize {Z a} g h := by
    suffices ∀ m n, ∃ x, x ≫ b.lens T a m = g m ∧ x ≫ b.lens T a n = g n from
      liftPorts T a g this
    intro m n
    have v := s.track.often (b.plane T) rfl (le_refl a)
    obtain ⟨k,r,s'⟩ := ((v m).and (v n)).exists
    have read (i) (p : (b.plane T).admits (s.track.place a k) (s.track.place a i)) :
        (g k ≫ section_ (b.lens T a k)) ≫ b.lens T a i = g i := by
      have e := b.square T (𝟙 a) p
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at e
      rw [← e, Category.assoc, IsSplitEpi.id_assoc, h]
    exact ⟨_, read _ r, read _ s'⟩

omit [HasLimitsOfSize.{0,0} C] in
lemma stretched : Threaded (b.sheet T) :=
  Threaded.map (Threaded.map b.threaded (bill s)) T

abbrev watch (a) : Mark s.k ((fleet s T).obj a) :=
  Threaded.starMark (b.stretched T) (b.beacon T) a

lemma watch_look (a n) :
    Twine (b.watch T a) ((b.meridian a n).map T) (look T a n) :=
  Threaded.read (b.stretched T) (b.beacon T) a n

variable {a c : Test P₀}

lemma step_under (e : Step P₀ a c) :
    ((rigging s).step e).under = (runs_s s).step e :=
  (rigging s).map_step (Restrict.forget _ _) e

lemma small (e : Step P₀ a c) (he : quiet e) (n) :
    ∃ lo : ((rigging s).step e).under.Allows s.p foot foot,
    ∃ hi : ((rigging s).step e).under.Allows s.p (rim n) (rim n),
      Twine (b.meridian a n) (b.meridian c n)
        ((((rigging s).step e).under.band s.p).app lo hi) := by
  rw [step_under]
  exact b.still e he n

lemma hush (e : Step P₀ a c) (he : quiet e) :
    Twine (b.watch T a) (b.watch T c) ((fleet s T).step e) := by
  intro x
  apply Inlet.ext T s.hp foot_eq (X := flot s c) rim_up
  intro n
  obtain ⟨lo,hi,w⟩ := b.small e he n
  have sq : (fleet s T).step e ≫ look T c n =
      look T a n ≫ T.map ((((rigging s).step e).under.band s.p).app lo hi) :=
    ((rigging s).map_step (float s T) e) ▸
      Inlet.map_port T s.hp foot_eq _ lo hi
  change _ ≫ look T c n = _ ≫ look T c n
  rw [Category.assoc, Category.assoc, sq, (b.watch_look T c n).comm,
    ← Category.assoc ((fleet s T).step e), sq, (b.watch_look T a n).comm_assoc,
    (w.map T).comm, Category.assoc]

lemma signals : Threaded.Signals (d := laws s T) (b.stretched T) (b.beacon T) where
  room := by
    change _ < Real.log s.p
    rw [P₀.T_eq]
    nlinarith [s.large, T₀_large]
  still := b.hush T

abbrev dial : Sweep s.k (fleet s T) :=
  (b.signals T).sweep

lemma digits (a n x) :
    let A := ((flot s a).floorBand 0 s.p).B foot (rim n)
    ∃ f : A ⟶ A, (rat s.R).map f = (b.meridian a n).cut x := by
  obtain ⟨f, e⟩ := b.integral a n x
  exact ⟨f, congrArg (bill s).map e⟩

end Lamp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
