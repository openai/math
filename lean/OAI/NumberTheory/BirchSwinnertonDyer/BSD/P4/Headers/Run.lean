module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers.Billed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoomTariff

/-! # The compact row -/

@[expose] public section
noncomputable section

/-! ## Cofinal polynomial pole budgets

At the places in S, add to the fixed profile the loose bound
`k (1+|n|)^k` (stage k, lane n). Exact cofinality, so in particular
one stage absorbs shifts from polynomial profiles. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide P2 Depth Rec Shore _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

structure Route (S : Finset Nat.Primes) where
  p : Profile
  tidy : Profile.Tidy p
  supp : ∀ i, Support S (p i)

namespace Route
variable {S : Finset Nat.Primes}

def bump (k : ℕ) (i : ℤ) : ℝ :=
  k * (1 + |intParam i|) ^ k

lemma bump_nonneg (k i) : 0 ≤ bump k i := by unfold bump; positivity

lemma bump_mono {k l : ℕ} (h : k ≤ l) (i) : bump k i ≤ bump l i :=
  mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (by simp) h) (by positivity) (by positivity)

lemma bump_poly (k) : Poly intParam (bump k) :=
  (Poly.const ..).mul (((Poly.const ..).add (Poly.refl _).abs).pow k)

lemma eventually_bump {f : ℤ → ℝ} (h : Poly intParam f) :
    ∀ᶠ k in atTop, ∀ i, f i ≤ bump k i := by
  obtain ⟨P,h⟩ := h
  obtain ⟨n,e⟩ := P.power'
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (2^n)] with k hk e' i
  calc
    _ ≤ P |intParam i| := (le_abs_self _).trans (h i)
    _ ≤ (2 + |intParam i|)^n := e _ (abs_nonneg _)
    _ ≤ (2 * (1 + |intParam i|))^n := by
        gcongr; linarith [abs_nonneg (intParam i)]
    _ ≤ bump k i := by
        rw [mul_pow]
        exact mul_le_mul (by exact_mod_cast e') (pow_le_pow_right₀ (by simp) hk)
          (by positivity) (by positivity)

variable (S)

open scoped Classical

abbrev here := S.image (fun p => (Place.finite p : Place ℚ))

def wind (k : ℕ) : Profile :=
  fun i => Finsupp.onFinset (here S) (fun v => if v ∈ here S then bump k i else 0) (fun _ h => by_contra fun hv => h (ite_eq_right hv))

lemma tidy_wind (k : ℕ) : Profile.Tidy (wind S k) where
  supp := ⟨here S,fun i v hv => by
    simp only [Finsupp.mem_support_iff, wind, Finsupp.onFinset_apply] at hv
    exact of_not_not fun h => hv (ite_eq_right h)⟩
  eval v := by
    simp only [wind,Finsupp.onFinset_apply]
    exact Poly.ite _ (bump_poly k) (.const ..)

variable {S} (a : Route S)

def loose (k : ℕ) : Route S where
  p := a.p + wind S k
  tidy := a.tidy.add (tidy_wind S k)
  supp i := (a.supp i).add (fun p h => by simp [wind,here,show p ∉ S from h])

lemma step (k) : a.p ≤ (a.loose k).p := by
  intro i v
  simp only [loose,wind,Pi.add_apply,Finsupp.add_apply,Finsupp.onFinset_apply,le_add_iff_nonneg_right]
  exact ite_nonneg (bump_nonneg k i) le_rfl

lemma mono {k l} (h : k ≤ l) : (a.loose k).p ≤ (a.loose l).p := by
  intro i v
  simp only [loose,wind,Pi.add_apply,Finsupp.add_apply,Finsupp.onFinset_apply,add_le_add_iff_left]
  split
  · exact bump_mono h _
  · exact le_rfl

/-- Cofinality on finite caps (i.e. ignoring the archimedean coordinate as usual). -/
lemma eventually (b : Route S) :
    ∀ᶠ k in atTop, Profile.Below b.p (a.loose k).p := by
  have : ∀ᶠ k in atTop, ∀ v : S, ∀ i,
      b.p i (.finite v) - a.p i (.finite v) ≤ bump k i :=
    eventually_all.mpr fun _ => eventually_bump ((b.tidy.eval _).sub (a.tidy.eval _))
  filter_upwards [this] with k h i p
  by_cases hp : p ∈ S
  · simpa [loose,wind,here,hp] using (sub_le_iff_le_add'.mp (h ⟨p,hp⟩ i))
  · rw [b.supp i p hp,(a.loose k).supp i p hp]

def fixed {p : Caps} (h : Support S p) : Route S :=
  ⟨fun _ => p, Profile.tidy_const _, fun _ => h⟩

lemma eventually_lane (i : ℤ) {p} (h : Support S p) :
    ∀ᶠ k in atTop, Below p ((a.loose k).p i) :=
  (a.eventually (fixed h)).mono fun _ hk => hk i

def level (i : ℤ) (v : S) : ℝ := -a.p i (.finite v)

lemma eventually_head (i : ℤ) (v : S) (d : ℝ) :
    ∀ᶠ k in atTop, (a.loose k).level i v ≤ d := by
  filter_upwards [a.eventually_lane i ((a.supp i).slot v.property d)] with k h
  exact (neg_le_neg (h v)).trans_eq (slot.depth ..).symm

end Route

end BSD.P4.Headers

/-! ## Splitting the quotient tower at a fixed cutoff -/

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide

variable {C : Type*} [Category* C] [Preadditive C]

namespace Quotient

variable {x y z x' y' z' : C}
variable {i : x ⟶ y} {q : y ⟶ z} {i' : x' ⟶ y'} {q' : y' ⟶ z'}

lemma map (h : Splits i q) (k : Splits i' q')
    (a : x ⟶ x') (b : y ⟶ y') (e : i ≫ b = a ≫ i') :
    ∃ c, q ≫ c = b ≫ q' :=
  h.ses.cokernel _ (by rw [reassoc_of% e,k.ses.zero,comp_zero])

lemma mono {b : y ⟶ y'} {c : z ⟶ z'}
    (h : Splits i q) (k : Splits i' q')
    (a : x ⟶ x') (e : i ≫ b = a ≫ i') (d : q ≫ c = b ≫ q')
    (ha : IsIso a) (hb : IsSplitMono b) :
    IsSplitMono c := by
  obtain ⟨r⟩ := hb.exists_splitMono
  obtain ⟨l,p⟩ := map k h (inv a) r.retraction (by
    rw [← cancel_epi a, ← reassoc_of% e, r.id, comp_id, IsIso.hom_inv_id_assoc])
  refine ⟨⟨l,?_⟩⟩
  have := h.ses.epi
  rw [← cancel_epi q, reassoc_of% d, p, r.id_assoc, comp_id]

/-- If stage transition quotients are same for fixed and loose
sections, then it induces isomorphism on horizontal quotients. -/
lemma iso {a : x ⟶ x'} {b : y ⟶ y'} {c : z ⟶ z'}
    {w : C} {p : x' ⟶ w} {r : y' ⟶ w}
    (h : Splits i q) (k : Splits i' q')
    (t : Splits a p) (u : Splits b r)
    (e : i ≫ b = a ≫ i') (d : q ≫ c = b ≫ q') (f : i' ≫ r = p) :
    IsIso c := by
  obtain ⟨t⟩ := t
  obtain ⟨s,g⟩ := u.ses.kernel (𝟙 _ - r ≫ t.s ≫ i') (by
    simp [sub_comp,f,t.s_p])
  have : Mono b := u.ses.mono
  have se : i' ≫ s = t.r ≫ i := by
    rw [← cancel_mono b, assoc, g, comp_sub, comp_id, reassoc_of% f,
      sub_eq_iff_eq_add, assoc, e, t.out]
  have bs : b ≫ s = 𝟙 _ := by
    rw [← cancel_mono b, assoc, g, comp_sub, comp_id, u.ses.zero_assoc,zero_comp,sub_zero,id_comp]
  obtain ⟨l,hl⟩ := map k h t.r s se
  refine ⟨l,?_,?_⟩
  · have := h.ses.epi
    rw [← cancel_epi q, reassoc_of% d, hl, reassoc_of% bs, comp_id]
  · have := k.ses.epi
    rw [← cancel_epi q', reassoc_of% hl, d, ← assoc, g]
    simp [sub_comp,k.ses.zero]

end Quotient

variable {X Y X' Y' : ℕ ⥤ C}

/-- Stagewise quotients of a tower map. -/
structure Quoin (i : X ⟶ Y) where
  obj : ℕ → C
  q n : Y.obj n ⟶ obj n
  split n : Splits (i.app n) (q n)

namespace Quoin
variable {i : X ⟶ Y} {i' : X' ⟶ Y'}
variable (P : Quoin i) (P' : Quoin i')

instance epi (n) : Epi (P.q n) := (P.split n).ses.epi

lemma step {n m} (f : n ⟶ m) :
    ∃ c, P.q n ≫ c = Y.map f ≫ P.q m :=
  Quotient.map (P.split n) (P.split m) (X.map f) _ (i.naturality f).symm

@[instance_reducible]
def tower : ℕ ⥤ C where
  obj := P.obj
  map f := (P.step f).choose
  map_id n := by
    rw [← cancel_epi (P.q n),(P.step _).choose_spec,Y.map_id,id_comp,comp_id]
  map_comp {n _ _} _ _ := by
    rw [← cancel_epi (P.q n),(P.step _).choose_spec,Y.map_comp,assoc,
      reassoc_of% (P.step _).choose_spec,(P.step _).choose_spec]

@[instance_reducible]
def π : Y ⟶ P.tower where
  app := P.q
  naturality _ _ f := (P.step f).choose_spec.symm

instance epi_app n : Epi (P.π.app n) := P.epi _
instance : Epi P.π := NatTrans.epi_of_epi_app _

/-- Induced map, characterized by the square. -/
lemma map (a : X ⟶ X') (b : Y ⟶ Y') (e : i ≫ b = a ≫ i') :
    ∃ c, P.π ≫ c = b ≫ P'.π := by
  have : ∀ n, ∃ c, P.π.app n ≫ c = b.app n ≫ P'.π.app n := fun n =>
    Quotient.map (P.split _) (P'.split _) (a.app n) (b.app n) (NatTrans.congr_app e n)
  choose c hc using this
  exact ⟨⟨c,fun n _ f => by
      rw [← cancel_epi (P.π.app n), ← P.π.naturality_assoc, hc, b.naturality_assoc,
        reassoc_of% hc,P'.π.naturality]⟩,
    by ext n; exact hc n⟩

theorem fixed (hx : ∀ n, IsIso (X.map (homOfLE (Nat.le_succ n))))
    (hy : ∀ n, IsSplitMono (Y.map (homOfLE (Nat.le_succ n)))) : Splits i P.π :=
  sweep _ _ P.split fun n =>
    Quotient.mono (P.split _) (P.split _) _ (i.naturality _).symm
      (P.π.naturality _).symm (hx n) (hy n)

end Quoin

namespace Towers
variable {D : Type*} [Category* D] [Preadditive D]

/-- Postcomposition tower functor. -/
abbrev post (F : C ⥤ D) := (Functor.whiskeringRight ℕ C D).obj F

end Towers

open Towers

namespace Quoin
variable {D : Type*} [Category* D] [Preadditive D]
variable {i : X ⟶ Y} {i' : X' ⟶ Y'}
variable (P : Quoin i) (P' : Quoin i')

lemma split_map (F : C ⥤ D) [F.Additive] (n) :
    Splits (((post F).map i).app n) (((post F).map P.π).app n) :=
  ⟨(P.split n).some.map F⟩

/-- Change cutoff in the quotient splitting by going back horizontally
on bands, then forward on loose poles. Often needs relaxation (F). -/
theorem moving (t : Splitting i P.π)
    (b : Y ⟶ Y') (c : P.tower ⟶ P'.tower)
    (e : P.π ≫ c = b ≫ P'.π)
    (F : C ⥤ D) [F.Additive]
    (h : ∀ n, IsIso (F.map (c.app n))) :
    Splits ((post F).map i') ((post F).map P'.π) := by
  let G := post F
  have : IsIso (G.map c) := (NatTrans.isIso_iff_isIso_app _).mpr h
  let s := inv (G.map c) ≫ G.map (t.s ≫ b)
  have hs : s ≫ G.map P'.π = 𝟙 _ := by
    dsimp only [s]
    rw [assoc, ← G.map_comp,assoc,← e,t.s_p_assoc,IsIso.inv_hom_id]
  obtain ⟨u,_⟩ := splits_of_section _ _ (P'.split_map F) s hs
  exact ⟨u⟩

end Quoin
end BSD.P4.Headers

/-! ## The span of sections, with bills -/

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide P2 Depth Rec Shore _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Lane system plus the estimates for compact layers. -/
structure Voyage (R : Realization) where
  X : ℤ → Shore R
  pilot i : (X i).QPilot
  fair : Fair intParam pilot

namespace Voyage

variable {R : Realization} (A : Voyage R) {S : Finset Nat.Primes}
variable {t u v : ℝ} {a b c : Route S}

lemma weather : Weather A.X := A.fair.fleet

@[instance_reducible]
def port (t : ℝ) (a : Route S) : Billed R .L :=
  ⟨(waves A.X t a.p).lane,(A.weather.waves t a.tidy).easy.lane⟩

lemma rate_raise (h : t ≤ u) (j : a.p ≤ b.p) :
    Bill .L (fun i => (fog R).map ((A.X i).raise h (.of_le (j i)))) := by
  exact R.W.extend_rembed.toRTransport.rwt
    (Shore.rate_raise A.fair.fleet.tame A.fair.fleet.tight a.tidy b.tidy h
      (fun i => .of_le (j i)))

@[instance_reducible]
def raise (h : t ≤ u) (j : a.p ≤ b.p) : A.port t a ⟶ A.port u b :=
  ⟨_,A.rate_raise h j⟩

@[simp]
lemma raise_app (h : t ≤ u) (j : a.p ≤ b.p) (i) :
    (A.raise h j).app i = (fog R).map ((A.X i).raise h (.of_le (j i))) := rfl

@[simp]
lemma raise_refl (t) (a : Route S) :
    A.raise (le_refl t) (le_refl a.p) = 𝟙 _ :=
  Billed.ext fun i => by rw [raise_app,Shore.raise_refl,(fog R).map_id]; rfl

@[reassoc (attr := simp)]
lemma raise_raise (h : t ≤ u) (j : a.p ≤ b.p) (k : u ≤ v) (l : b.p ≤ c.p) :
    A.raise h j ≫ A.raise k l = A.raise (h.trans k) (j.trans l) :=
  Billed.ext fun i => by rw [Billed.comp_app,raise_app,raise_app,
    ← Functor.map_comp,Shore.raise_raise,raise_app]

open Billed

lemma dry_raise (h : t ≤ u) (j : a.p ≤ b.p) :
    IsSplitMono ((damp R).map (A.raise h j)) := by
  refine ⟨⟨⟨_,Bill.comp (m:=.dry)
    (Fleet.port_inl A.fair.fleet u b.tidy)
    (Fleet.port_fst A.fair.fleet t a.tidy)⟩,
    Billed.ext fun i => ?_⟩⟩

  change (A.raise h j).app i ≫ ((A.X i).portFrame u (b.p i)).inl ≫ _ = 𝟙 _
  rw [raise_app,portFrame_inl, ← assoc, ← Functor.map_comp,raise_β, ← portFrame_inl]
  exact ((A.X i).portFrame ..).inl_fst

/-! For cutoff runs in ℕ, normally fixed-zero or n. -/

abbrev Pace := ℕ →o ℝ

def diagonal : Pace := ⟨(↑),Nat.mono_cast⟩

def still : Pace := ⟨fun _ => 0,monotone_const⟩

lemma fixed_le : still ≤ diagonal := fun _ => Nat.cast_nonneg _

@[instance_reducible]
def fixed (a : Route S) (t : Pace) : ℕ ⥤ Billed R .L where
  obj n := A.port (t n) a
  map f := A.raise (t.monotone f.le) le_rfl
  map_id _ := A.raise_refl ..
  map_comp _ _ := (A.raise_raise ..).symm

@[instance_reducible]
def free (a : Route S) (t : Pace) : ℕ ⥤ Billed R .L where
  obj n := A.port (t n) (a.loose n)
  map f := A.raise (t.monotone f.le) (a.mono f.le)
  map_id _ := A.raise_refl ..
  map_comp _ _ := (A.raise_raise ..).symm

@[instance_reducible]
def entry (a : Route S) (t : Pace) : A.fixed a t ⟶ A.free a t where
  app n := A.raise le_rfl (a.step n)
  naturality _ _ f := (A.raise_raise (t.monotone f.le) le_rfl le_rfl (a.step _)).trans
    (A.raise_raise le_rfl (a.step _) (t.monotone f.le) (a.mono f.le)).symm

@[instance_reducible]
def gainFixed (a : Route S) {t u : Pace} (h : t ≤ u) :
    A.fixed a t ⟶ A.fixed a u where
  app n := A.raise (h n) le_rfl
  naturality _ _ f := (A.raise_raise (t.monotone f.le) le_rfl (h _) le_rfl).trans
    (A.raise_raise (h _) le_rfl (u.monotone f.le) le_rfl).symm

@[instance_reducible]
def gainFree (a : Route S) {t u : Pace} (h : t ≤ u) :
    A.free a t ⟶ A.free a u where
  app n := A.raise (h n) le_rfl
  naturality _ _ f := (A.raise_raise (t.monotone f.le) (a.mono f.le) (h _) le_rfl).trans
    (A.raise_raise (h _) le_rfl (u.monotone f.le) (a.mono f.le)).symm

lemma gain_square (a : Route S) {t u : Pace} (h : t ≤ u) :
    A.entry a t ≫ A.gainFree a h = A.gainFixed a h ≫ A.entry a u :=
  NatTrans.ext (funext fun n =>
    (A.raise_raise le_rfl (a.step n) (h n) le_rfl).trans
      (A.raise_raise (h n) le_rfl le_rfl (a.step n)).symm)

end Voyage
end BSD.P4.Headers

/-! ## Increasing closures and principal parts, layerwise -/

namespace BSD.P4.Headers

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide P2 Depth Rec Shore _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Laurent Docks

variable {R : Realization} {S : Finset Nat.Primes}
namespace Route
open scoped Classical

lemma increase {a b : Route S} (e : a.p ≤ b.p) (i) :
    Increase sky (here S) (a.p i) (b.p i) where
  closed := by
    rintro ⟨v,hv⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact finite_closed p
  le := (Below.of_le (e i)).covers
  eq v h w := by
    cases v with
    | finite p =>
      have : (p : Nat.Primes) ∉ S := fun hp => w (Finset.mem_image_of_mem _ hp)
      rw [a.supp i p this,b.supp i p this]
    | infinite u => cases u; exact (h arch_mem).elim

end Route

namespace Voyage
open Route Log

variable (A : Voyage R) (t : ℝ) {a b : Route S}
variable (e : a.p ≤ b.p)

@[instance_reducible]
def widen (i) := (((A.X i).sea t).increaseΓSES arch_mem (increase e i)).map (fog R)

lemma widen_in (i) :
    (A.raise (le_refl t) e).app i =
      (fog R).map (((A.X i).sea t).enlarge arch_mem (increase e i).enlarge) := by
  rw [raise_app]
  refine congrArg _ ((A.X i).embed_ext _ (fun {_} hc u => ?_))
  rw [embed_raise]
  exact (((A.X i).sea t).embed_enlarge _ _ hc u.covers).symm

@[instance_reducible]
def wideQ (i) :=
  (fog R).map (((A.X i).sea t).readGains arch_mem (increase e i))

lemma wide_rate :
    Bill .L (A.wideQ t e) ∧
    Bill .L (fun i => (A.widen t e i).r) ∧
    Bill .L (fun i => (A.widen t e i).s) := by
  have h := A.fair.fleet.tame
  have r := A.fair.fleet.tight
  have q := (h.home t (Raw.pack _) a.tidy).increaseΓSES
    (h.home t (Raw.pack _) b.tidy) (h.frame (.const _ t))
    (.const ..) (increase e)
  have ma := r.home_H t (Raw.pack _) a.tidy
  have mb := r.home_H t (Raw.pack _) b.tidy
  have m := ma.max mb
  let cast := R.W.extend_rembed.toRTransport
  exact ⟨cast.rwt (ZeroLag.of_drop q.proj (.const _ 0) (fun i => Model.readGains_drop ..)),
    cast.rwt (ZeroLag.of_drop q.r ((Poly.const _ 2).mul (m.congr (fun _ => (Int.cast_max ..).symm)).abs)
      (fun _ => (Model.increaseΓSES_r_fringe ..).drop)),
    cast.rwt (ZeroLag.of_drop q.s ((Poly.const _ 2).mul ma.abs)
      (fun _ => (Model.increaseΓSES_s_fringe ..).drop))⟩

@[instance_reducible]
def head : Billed R .L :=
  ⟨_,Bill.target (A.wide_rate t e).1⟩

@[instance_reducible]
def gain : A.port t b ⟶ A.head t e :=
  ⟨_,(A.wide_rate t e).1⟩

lemma widen_splits :
    Splits (A.raise (le_refl t) e) (A.gain t e) := by
  have rate := (A.wide_rate t e).2
  exact ⟨Billed.split _ _ (fun i =>
    let s := A.widen t e i
    { r := s.r, s := s.s, s_p := s.s_p
      zero := by rw [widen_in]; exact s.zero
      i_r := by rw [widen_in]; exact s.i_r
      total := by rw [widen_in]; exact s.total })
    rate.1 rate.2⟩

@[instance_reducible]
def heads (a : Route S) (t : Pace) : Quoin (A.entry a t) where
  obj n := A.head (t n) (a.step n)
  q _ := A.gain _ _
  split _ := A.widen_splits _ _

lemma here_splits (a : Route S) :
    Splits (A.entry a still) (A.heads a still).π := by
  apply Quoin.fixed
  · intro n
    change IsIso (A.raise (le_refl 0) (le_refl a.p))
    rw [raise_refl]
    infer_instance
  · intro n
    obtain ⟨s⟩ := A.widen_splits 0 (a.mono (Nat.le_succ n))
    exact ⟨⟨s.r,s.i_r⟩⟩

end Voyage

open Billed

lemma visible {X Y : Billed R .L} (f : X ⟶ Y)
    (hp : ∀ i x, 0 ≤ (Y.obj i).seq.d x)
    (h : IsIso ((mist R).map f)) :
    IsIso ((brine R).map f) := by
  obtain ⟨g,a,b⟩ := h.1
  refine ⟨⟨_,{ g.bill with toRWt := g.bill.toRWt.upgrade_L hp }⟩,
    Billed.ext (fun i => congrArg (fun x => x.app i) a),
    Billed.ext fun i => congrArg (fun x => x.app i) b⟩

namespace Voyage
variable (A : Voyage R)

@[instance_reducible]
def step {t u : ℝ} (h : t ≤ u) : Billed R .safe :=
  ⟨_,Bill.target (m:=.safe) (A.fair.stage_snd h (Profile.tidy_const 0))⟩

@[instance_reducible]
def board {t u : ℝ} (h : t ≤ u) (a : Route S) :
    (mist R).obj (A.port u a) ⟶ A.step h :=
  ⟨_,A.fair.stage_snd h a.tidy⟩

lemma stage {t u : ℝ} (h : t ≤ u) (a : Route S) :
    Splits ((mist R).map (A.raise h le_rfl)) (A.board h a) :=
  ⟨Billed.split _ _
    (fun i =>
      let s := (A.pilot i).chart.stage h (a.p i)
      ⟨s.fst,s.inr,s.inl_snd,s.inl_fst,s.inr_snd,s.total⟩)
    (A.fair.stage_fst h a.tidy) (A.fair.stage_inr h a.tidy)⟩

open Towers

lemma head_nonneg (t : ℝ) {a b : Route S} (e : a.p ≤ b.p) (i) (x) :
    0 ≤ ((A.head t e).obj i).seq.d x := le_rfl

/-- The principal-part bands do not change with cutoff.
Compare the loose and fixed sections stages via their common step. -/
lemma across {t u : Pace} (h : t ≤ u) (a : Route S)
    (c : (A.heads a t).tower ⟶ (A.heads a u).tower)
    (hc : (A.heads a t).π ≫ c = A.gainFree a h ≫ (A.heads a u).π) (n) :
    IsIso ((brine R).map (c.app n)) := by
  let F := post (mist R (m:=.L))
  have e := congrArg F.map (A.gain_square a h)
  have d := congrArg F.map hc
  simp only [Functor.map_comp] at e d
  exact visible _ (A.head_nonneg _ (a.step n))
    (Quotient.iso
      ((A.heads a t).split_map (mist R) n) ((A.heads a u).split_map _ _)
      (A.stage (h n) a) (A.stage (h n) (a.loose n))
      (NatTrans.congr_app e n)
      (NatTrans.congr_app d n)
      (Billed.ext fun i => (A.pilot i).chart.raise_board (h n) le_rfl
        (.of_le (a.step n i))))

/-- Pass between cutoffs on the bands to reuse the integral,
compatible splitting constructed at the single cutoff zero.
This gives an ind-splitting with estimates uniform in families. -/
theorem diagonal_splits (a : Route S) :
    Splits ((post (brine R)).map (A.entry a diagonal))
      ((post (brine R)).map (A.heads a diagonal).π) := by
  obtain ⟨s⟩ := A.here_splits a
  obtain ⟨c,hc⟩ := (A.heads a still).map (A.heads a diagonal)
    _ _ (A.gain_square a fixed_le)
  exact (A.heads a still).moving _ s _ c hc _ (A.across _ _ _ hc)

end Voyage
end BSD.P4.Headers

end OAI.NumberTheory.BirchSwinnertonDyer
