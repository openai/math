module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Jury
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency.Circulation

/-!
# Offer from the root probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Brand

section

variable {C : Type} [SmallCategory C] {a b₀ c a' b' c' : Brand C}
  {X Y X' Y' X'' Y'' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} {h : X'' ⟶ Y''}

lemma climb_right (ac : Across a a' f g) (cc : Across c c' f h)
    (t : a * b₀ = c) (t' : a' * b' = c') :
    Across b₀ b' g h := by
  rw [eq_inv_mul_iff_mul_eq.mpr t, eq_inv_mul_iff_mul_eq.mpr t']
  exact ac.symm.trans cc

lemma climb_left (cc : Across (a*b₀) (a'*b') f h) (bc : Across b₀ b' g h) :
    Across a a' f g := by
  simpa using cc.trans bc.symm

end

attribute [local irreducible] DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


variable [WakeLaw] [S.Pulls] [U.CI] [V.CI]
variable [CertLaw] [PrismLaw] [PIT.Rollout.Tools] [InkLaw]
variable {p W R m}
variable (l : a.Inked A m) (l' : a'.Inked B m) (r : R.Ready W m)
  (hm : Snug L m)
variable {u : Cider p a A m} (o : Fragrant u)
include l l' r hm o

omit [PrismLaw] [InkLaw] in
private lemma reach_color (i) (v) (c : Cover g X X') (k : Cover g Y Y')
    (f : (rainbow p).arr X Y) :
    ∀ᶠ t in probeHigh d,
      Across (vertex (corner d t.level) (way p W R m i v c))
             (vertex (corner d t.level) (way p W R m i v k))
        ((bell p i).h.map (atV (u.act v f) (corner d t.level)))
        ((a'.snapshot B m t).map (B.parcel (W.echo v) (pressIn m (beach p i c k f)))) := by
  filter_upwards [o v f, l.opens.high v] with t h s
  obtain ⟨e, he⟩ := R.exists_cert W l.opens l'.opens s
  have j := beach_step p i (c.zip e) (k.zip e) ((rainbow p).A.wr f (a.page v t))
  rw [beach_wr] at j
  refine climb_right (h.push _) (j.trans ?_)
    (doorway p l l' r i v c s he) (doorway p l l' r i v k s he)
  have s' := (R.sees W v t).mp s
  have := l'.iso _ X' t s'
  have := l'.iso _ Y' t s'
  rw [trail_eq, trail_eq, across]
  exact l'.parcel hm.le W.right.valid (W.echo v) (press_store hm _) rfl t s'

private lemma way_color (i) (v) (c : Cover g X X') (k : Cover g Y Y')
    (f : (rainbow p).arr X Y) :
    Across (way p W R m i v c) (way p W R m i v k)
      (((turret p d).u i).h.map (u.act v f))
      ((a'.lamp B m).h.map (B.parcel (W.echo v) (pressIn m (beach p i c k f)))) := by
  refine test_corner y.good (l'.lit _ _) (l'.lit _ _)
    (way_fits p r i v c) (way_fits p r i v k) ?_
  filter_upwards [reach_color l l' r hm o i v c k f] with t h
  have e := atV_post_enh (bell p i) (u.act v f) (corner d t.level)
  exact (e.symm ▸ h :)

theorem offer_lakes [PricingAPI] :
    Offer (Q := W.pier) (Y := turret p d) (lakes p A W m) (R.leg W m) u := by
  intro i v X Y f
  obtain ⟨_,⟨c⟩⟩ := H.k.exists_cover X
  obtain ⟨_,⟨k⟩⟩ := H.k.exists_cover Y
  have t := Across.push (beaches p W i v hm f c k) (a'.lamp B m)
  unfold link
  rw [Currency.tur_d, DGCat.eta_h_map, post_eta,
    map_mul,map_mul,vertex_pre,vertex_pre]
  exact climb_left (way_color l l' r hm o i v c k f) t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
