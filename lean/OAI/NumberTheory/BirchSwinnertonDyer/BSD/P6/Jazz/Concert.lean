module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Arrangement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Hub

/-!
# Assembly of Tie and equations

First work over an abstract Combo. Given factors with transition
identities and delay we already have a Tie. The motion action tests on face
coefficients give the tests on the whole map, using biproduct frames.
The Turns condition on the diagonal, interpreted in extended
coordinates, has exactly the form of Plays.

We conclude for the arrangement coming from an actual Deck.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Log P3.Vol
open P4.Dawn P4.Snake P4.Maneuver
open Motion Gear

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C]
  {W : C}
  {r s t : Region W} {R : Ray W} {T : Theme} {p : Backdrop W}

namespace Combo

variable (X : Combo T p) (f : X.track.factors) (h : ∀ d, X.Stays f d) (k : X.Cozy f)

def tie :
    Route.Tie (p.joint .ba) (p.joint .al) X.u X.w X.B.go X.L.go where
  L := X.N.term
  thin := X.N.thin
  back := X.dDelta f
  η := X.dCo f
  e := X.dEv f
  chain_η := (X.restrict f).η_comm
  chain_e := (X.restrict f).e_comm
  adj_back := X.adj_delta f h
  adj_η := X.adj_co f h
  adj_e := X.adj_ev f h
  square := (X.restrict f).δδ
  bounded i := ⟨T.A.card, fun n hn => X.N.empty n (fun a ha h => hn (by
    have := idx_lt_card ha
    unfold note at h; omega)) i⟩
  warm_back := k.warmDelta
  warm_η := k.warmCo
  warm_e := k.warmEv

end Combo

/-! ## Using facewise action tests -/

namespace Promotion
section
variable {A : Type*} [Category* A] [Preadditive A] (M : Bimod A)
  {X Y Z u v : A}
  (a : M.Hom X X) (b : M.Hom Y Y) (c : M.Hom Z Z)

lemma closed_left (i : u ⟶ Y) :
    ClosedAdd (fun f => M.Equivar (f ≫ i) a b) where
  zero := by rw [zero_comp]; exact Bimod.Square.zero ..
  add f g hf hg := by rw [Preadditive.add_comp]; exact hf.add hg

lemma closed_right (i : X ⟶ u) :
    ClosedAdd (fun f => M.Equivar (i ≫ f) a b) where
  zero := by rw [comp_zero]; exact Bimod.Square.zero ..
  add f g hf hg := by rw [Preadditive.comp_add]; exact hf.add hg

lemma insert_right (i : Y ≅ u) (j : Z ≅ v) (f : X ⟶ u) (g : u ⟶ v)
    (hf : M.Equivar (f ≫ i.inv) a b)
    (hg : M.Equivar (i.hom ≫ g ≫ j.inv) b c) :
    M.Equivar ((f ≫ g) ≫ j.inv) a c := by
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hf.comp hg

lemma insert_left (i : X ≅ u) (j : Y ≅ v) (f : v ⟶ Z) (g : u ⟶ v)
    (hf : M.Equivar (j.hom ≫ f) b c)
    (hg : M.Equivar (i.hom ≫ g ≫ j.inv) a b) :
    M.Equivar (i.hom ≫ g ≫ f) a c := by
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hg.comp hf

end

variable (h : r.Joint s t) {X X' : PCat r.stage} {Y Y' : PCat s.stage}
  {V : t.Vacuum Motion.Place.cost}
  (a : R.On r X) (b : R.On s Y) (v : R.Wire V)
  (a' : R.On r X') (b' : R.On s Y')

lemma coClosed : ClosedAdd (R.Co h a b v) :=
  closed_left (R.jet t false) ((R.embed t false).edge v)
    ((R.embed t false).edge ((R.tensor h).edge a b))
    (h.staticSoft X Y).iso.inv

lemma evClosed : ClosedAdd (R.Ev h a b v) :=
  closed_right (R.jet t false) ((R.embed t false).edge ((R.tensor h).edge a b))
    ((R.embed t false).edge v)
    (h.staticSoft X Y).iso.hom

variable {h a b v a' b'}

lemma steady (a : R.On r X) :
    R.Safe r a a (𝟙 _) :=
  Bimod.Square.id ..

/-- Compose coevaluation with an equivariant map on the positive
factor, respecting the motion test. The static comparison in the
definition of `Ray.Co` is the same as the one in `Test.tensor`. -/
lemma coInsert {f} (hf : R.Co h a b v f) {g} (hg : R.Safe r a a' g) :
    R.Co h a' b v (f ≫ h.k.map g (𝟙 _)) :=
  insert_right (R.jet t false) ((R.embed t false).edge v)
    ((R.embed t false).edge ((R.tensor h).edge a b))
    ((R.embed t false).edge ((R.tensor h).edge a' b))
    (h.staticSoft X Y).iso (h.staticSoft X' Y).iso
    f (h.k.map g (𝟙 _))
    hf (Ray.Test.tensor h hg (steady b))

lemma evInsert {f} (hf : R.Ev h a b v f) {g} (hg : R.Safe s b' b g) :
    R.Ev h a b' v (h.k.map (𝟙 _) g ≫ f) :=
  insert_left (R.jet t false)
    ((R.embed t false).edge ((R.tensor h).edge a b'))
    ((R.embed t false).edge ((R.tensor h).edge a b))
    ((R.embed t false).edge v)
    (h.staticSoft X Y').iso (h.staticSoft X Y).iso
    f (h.k.map (𝟙 _) g)
    hf (Ray.Test.tensor h (steady a) hg)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid

lemma coRead {f : Co h X Y V} {g : CoD h X Y V}
    (hf : MobileCo R a b v f) (e : Records (walk t) f g) :
    R.Co h a b v g :=
  (congrArg (R.Co h a b v) e.map_eq).mp hf

lemma evRead {f : Ev h X Y V} {g : EvD h X Y V}
    (hf : MobileEv R a b v f) (e : Records (walk t) f g) :
    R.Ev h a b v g :=
  (congrArg (R.Ev h a b v) e.map_eq).mp hf

end Promotion

namespace Combo

variable {X : Combo T p} {f : X.track.factors}
  {a : ∀ n, Sounds T n → R.On p.a (X.N.term n)}

open Classical in
def rest (a : ∀ n, Sounds T n → R.On p.a (X.N.term n)) (n : ℤ) : R.On p.a (X.N.term n) :=
  if h : Sounds T n then a n h else 0

lemma sounds_of {n} (h : ¬ IsZero (X.diagonal.back n)) : Sounds T n :=
  of_not_not fun hn => h (X.N.off_diagonal hn)

lemma rest_eq {n} (h : Sounds T n) : rest a n = a n h :=
  dite_eq_left h

variable {b : Sockets (s := p.b) R X.B.arc.faces}
  {l : Sockets (s := p.l) R X.L.arc.faces}
  {u : R.Wire X.u} {w : R.Wire X.w}
  (m : X.Moved f R b l u w a)
include m

-- Expand along the positive frame. At a nonzero negative term,
-- each face component passes the test by `m`. Reinserting it
-- (coInsert / evInsert) preserves the test by Plugs.
lemma diagonal_co {β : Tones (s := p.b) R X.B.arc.curve}
    (hb : Plugs (s := p.b) R X.B.drv b β) (n) :
    R.Co (p.joint .ba) (β n) (rest a n) u (X.dCo f n) :=
  Promotion.into X.diagonal (X.restrict f) n
    (R.Co (p.joint .ba) (β n) (rest a n) u)
    (fun i => R.Co (p.joint .ba) (b i) (rest a n) u)
    (Promotion.coClosed ..)
    (fun i _ h => by
      have := Promotion.coInsert h (hb.ι n i)
      exact this)
    (fun nz i => by
      rw [rest_eq (sounds_of nz)]
      exact Promotion.coRead (m.co (sounds_of nz) i) (X.playback.push_inFace f n i))

lemma diagonal_ev {γ : Tones (s := p.l) R X.L.arc.curve}
    (hc : Plugs (s := p.l) R X.L.drv l γ) (n) :
    R.Ev (p.joint .al) (rest a n) (γ n) w (X.dEv f n) :=
  Promotion.out X.diagonal (X.restrict f) n
    (R.Ev (p.joint .al) (rest a n) (γ n) w)
    (fun i => R.Ev (p.joint .al) (rest a n) (l i) w)
    (Promotion.evClosed ..)
    (fun i _ h => by
      have := Promotion.evInsert h (hc.π n i)
      exact this)
    (fun nz i => by
      rw [rest_eq (sounds_of nz)]
      exact Promotion.evRead (m.ev (sounds_of nz) i) (X.playback.push_outFace f n i))

lemma signals
    (h : ∀ d, X.Stays f d) (k : X.Cozy f)
    {β : Tones (s := p.b) R X.B.arc.curve}
    {γ : Tones (s := p.l) R X.L.arc.curve}
    (hb : Plugs (s := p.b) R X.B.drv b β)
    (hc : Plugs (s := p.l) R X.L.drv l γ) :
    Nonempty ((X.tie f h k).Signal R β γ u w) :=
  ⟨⟨rest a, diagonal_co m hb, diagonal_ev m hc⟩⟩

end Combo

/-! ## Conjugation for extended coordinates -/

/-- Formal lemma: undo endpoint identifications in a homotopy
commuting triangle. -/
lemma clothe_triangle {A : Type*} [Category* A] [Preadditive A]
    {S L B L' B' : CochainComplex A ℤ}
    (i : L ≅ L') (j : B ≅ B')
    (l : S ⟶ L') (b : S ⟶ B') (g : L ⟶ B)
    {l₀ : S ⟶ L} {b₀ : S ⟶ B}
    (hl : l₀ = l ≫ i.inv) (hb : b₀ = b ≫ j.inv)
    (h : Nonempty (Homotopy (l₀ ≫ g) b₀))
    (δ : ∀ n, L'.X n ⟶ B'.X n)
    (eq : ∀ n, δ n = i.inv.f n ≫ g.f n ≫ j.hom.f n) :
    ∃ g' : L' ⟶ B', (∀ n, g'.f n = δ n) ∧
      Nonempty (Homotopy (l ≫ g') b) := by
  cases hl; cases hb
  refine ⟨i.inv ≫ g ≫ j.hom, fun n => (eq n).symm, ?_⟩
  obtain ⟨h⟩ := h
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    Nonempty.intro (h.compRight j.hom)

namespace Combo

variable (X : Combo T p) {ρ σ : Motion.Place → End W}
  (l : p.l.Adds X.u p.all ρ) (b : p.b.Adds X.w p.all σ)

abbrev source :=
  (X.L.go.map l.extend).cut p.all.stage.Dcut

abbrev target :=
  (X.B.go.map b.extend).cut p.all.stage.Dcut

abbrev rawSource :=
  stop (p.key.μ .bal).flip X.L.diagonal.curve X.u.softD

abbrev rawTarget :=
  stop (p.key.μ .bal') X.B.diagonal.curve X.w.softD

def padSource : X.rawSource ≅ X.source l :=
  (Padding.left l).clothe X.L

def padTarget : X.rawTarget ≅ X.target b :=
  (Padding.right b).clothe X.B

lemma performs
    (f : X.track.factors)
    (h : ∀ d, X.Stays f d) (k : X.Cozy f)
    (turns : X.track.Turns f)
    (tapL : X.Y.diagonal.curve ⟶ X.source l)
    (tapB : X.Y.diagonal.curve ⟶ X.target b)
    (hl : X.r.pull = tapL ≫ (X.padSource l).inv)
    (hb : X.s.pull = tapB ≫ (X.padTarget b).inv) :
    ∃ g : X.source l ⟶ X.target b,
      (∀ n, g.f n = (X.tie f h k).snake l b n) ∧
      Nonempty (Homotopy (tapL ≫ g) tapB) := by
  refine clothe_triangle (X.padSource l) (X.padTarget b) tapL tapB
    ((X.restrict f).pass p.key.σ)
    hl hb (X.playback.push_turns f turns)
    ((X.tie f h k).snake l b) (fun n => ?_)
  -- `pass` in each degree is `cross`. With the endpoint
  -- unitors on either side this is exactly `snake`.
  rfl

end Combo

/-! ## Gear application -/

open P3.Stars Epoch

lemma plugs_riff {K V : Finset ℝ} {tune : Tempo} {m : tune.Tuned K} {st : K ⊆ V}
    {X : Short V ⥤ PCat r.stage} (x : Lyre X m st)
    {a : Sockets (s := r) R X} {u}
    (h : Hums (s := r) R x.drv a u) :
    Plugs (s := r) R (riff x).drv (a.sample (sample m st)) u :=
  ⟨h.π, h.ι⟩

variable {e : Epoch} {q : ℝ → ℝ} {h : e.Zone T.all}
  (d : Chord.Deck e T h q) (N : Bass (e.region T.A) T)
  (f : (arrangement d N).track.factors)
  (stays : ∀ r, (arrangement d N).Stays f r) (cozy : (arrangement d N).Cozy f)

lemma resonant (moving : Responsive d N f) :
    d.Resonant ((arrangement d N).tie f stays cozy) := by
  intro ray j β γ u w hb hc iu iw
  obtain ⟨a, m⟩ := moving ray j u w iu iw
  have B := plugs_riff (r := e.region T.B) d.b hb
  have L := plugs_riff (r := e.region T.L) d.l hc
  have := Combo.signals m stays cozy (β := β) (γ := γ) B L
  exact this

lemma plays (turns : (arrangement d N).track.Turns f) :
    d.Plays ((arrangement d N).tie f stays cozy) := by
  have hl := growL h q
  have hb := growB h q
  suffices d.PlaysAt ((arrangement d N).tie f stays cozy) hl hb by
    intro _ _ l b; exact d.playsAt_mono this l b
  have := (arrangement d N).performs
    (hl.adds Motion.Place.cost T.split_L)
    (hb.adds Motion.Place.cost T.split_B)
    f stays cozy turns (d.tapL hl) (d.tapB hb)
    (by rfl) (by rfl)
  exact this

public theorem performed
    (turns : (arrangement d N).track.Turns f)
    (stable : ∀ r, (arrangement d N).Stays f r) (cozy : (arrangement d N).Cozy f)
    (responsive : Responsive d N f) :
    ∃ a : d.Lacing, d.Plays a ∧ d.Resonant a :=
  ⟨_, plays d N f stable cozy turns, resonant d N f stable cozy responsive⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
