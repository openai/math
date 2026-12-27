module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Flash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Chromakey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Band.Crossfade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Sponsor.Broadcast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective

/-!
# The absolute calculations in situ; descent to local comparisons

`Band.absolute` applies in any suitable finite cabin — including
when every cabin axis is active. The comparison theorems recover
the formal cohomology (quasi-isomorphism in a range, *the actual
map*), not only a length.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute
open _root_.CategoryTheory CategoryTheory Raw Common Mobile Formal
open scoped Classical

variable {C : P4.Context} {J : Finset ℝ} {p ℓ : Nat.Primes} {D : Sheet C} {u : Bench C J p}

namespace Factory

variable {M : FAb}

public theorem stock (p : Nat.Primes) (b : Cabin C) (hm : Admissible {ℓ} M.obj) :
    Nonempty (Band b p M) := by
  obtain ⟨n,k⟩ := hm.killedBy_prime_pow
  have k' : ℓ.val ^ n • 𝟙 M.obj = 0 := by ext x; exact k x
  obtain ⟨e⟩ := Sponsor.make (R := C.R) (p := p) n b.refined k'
  exact ⟨⟨e⟩⟩

namespace Band

variable {b : Cabin C} (S : Band b p M) (s : Stadium b u D)
variable (size : 7 ≤ J.card) (hne : p ≠ ℓ) (hm : Admissible {ℓ} M.obj)

public lemma wire (D : Sheet C) (A : ModuleCat ℤ) : IsIso (D.wTagObj A).bf :=
  inferInstanceAs (IsIso (D.wTag.bf.app A))

attribute [local instance] wire

public abbrev coating : (S.test s).camera.Coat (E := incl C) (D.wTagObj M.obj) :=
  (S.test s).coat _

public theorem absolute
    (size : 7 ≤ J.card) (hne : p ≠ ℓ) (hm : Admissible {ℓ} M.obj)
    {W : Coloring} {T} (t : Wallpaper.Suites J T) :
    Expect u.τ (reach J) (((S.coating s).form.board W).hang T) (Negative.fare C) := by
  have : Module.Finite ℤ M.obj := Module.Finite.of_finite
  have : IsIso (D.wTagObj M.obj).ba := D.wTag_ba _
  exact (S.test s).expect_suite (S.ok s size hne hm) _ t

abbrev lens : Lens (S.installation s size hne hm) :=
  ⟨S.coating s,fun A => S.strict (a := item A) (s.hit A)⟩

end Band
end Factory

open Factory

variable {i : ℤ}

theorem Lit.quasi {X : Station u.n} {v : View p X.ι}
    [IsTopologicalGroup X.Q] [CompactSpace X.Q] [TotallyDisconnectedSpace X.Q]
    [IsTopologicalGroup X.H] [CompactSpace X.H] (h : Lit u X v)
    (surj : Function.Surjective v.deg)
    (range : ∀ d, d ∈ v.w.range ↔ ∃ n : ℤ, v.deg d = ZHat.gen ^ n)
    (good : Deck.SourceGood X.M.obj X.ι v.deg u.τ)
    (size : 7 ≤ J.card) (hne : p ≠ ℓ) (hm : Admissible {ℓ} X.A.obj)
    (hi : i ≤ reach J) :
    QuasiIsoAt (X.evalC .f D J) i := by
  obtain ⟨b,s⟩ := stadium u D
  obtain ⟨S⟩ := stock p b hm
  exact h.compare (S.lens s size hne hm) surj range good Negative.fare_upgrade
    (fun _ => S.absolute s size hne hm Wallpaper.suites_all) hi

namespace Flash

lemma degree_zero (x : WeilGroup p) :
    localDegreeMap ℚ_[p] (WeilGroup.gal x) = 1 ↔ x.deg = 0 := by
  rw [WeilGroup.degree_gal]
  exact ⟨fun h => WeilGroup.gen_zpow_inj (by rw [h,zpow_zero]),
    fun h => by rw [h,zpow_zero]⟩

abbrev laurView (p : Nat.Primes) : View p (here p).loc where
  q := .id _
  surj := Function.surjective_id
  w := WeilGroup.gal.toMonoidHom
  deg := localDegreeMap ℚ_[p]
  degree := degree_zero
  deck _ := rfl

abbrev discView (p : Nat.Primes) : View p (discι p) where
  q := discProj p
  surj := GalRam.proj_surjective _ _
  w := ((discDeg p).comp WeilGroup.gal).toMonoidHom
  deg := .id _
  degree := degree_zero
  deck x := (discEmb_degree (Ref.canon ℚ) (ratPlace p) (WeilGroup.gal x)).symm

variable {T : Type} [Group T] [TopologicalSpace T]

public theorem laur (D : Sheet C)
    (live : (J : Set ℝ) ⊆ C.model.axes) (size : 7 ≤ J.card) (hi : i ≤ reach J)
    {v : FPlace ℚ} (hne : v.p ≠ ℓ)
    (γ : Dial (Place.finite v).loc T) (M : FRep T) (hm : Admissible {ℓ} M.obj) :
    QuasiIsoAt (((ratLaur (.finite v)).station γ M).evalC .f D J) i := by
  let u : Bench C J v.p := ⟨.laur,live⟩
  let X := (ratLaur (.finite v)).station γ M
  have a : Lit u X (laurView v.p) :=
    ⟨rfl,ratLaur_tags _,fun e => Node.Agree.laur_iff.mp e⟩
  exact a.quasi (localDegreeMap_surjective _) WeilGroup.mem_range_gal
    (Deck.sourceGood_laur v.p X.M.obj (Place.finite v).loc (Place.finite v).loc_injective
      (fun d => hne (Finset.mem_singleton.mp (hm _ d))))
    size hne hm hi

lemma disc_range (d : Multiplicative ZHat) :
    d ∈ (discView p).w.range ↔ ∃ n : ℤ, d = ZHat.gen ^ n := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,WeilGroup.degree_gal x⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨x,rfl⟩ := WeilGroup.deg_surjective (p := p) n
    exact ⟨x,WeilGroup.degree_gal _⟩

public theorem disc (D : Sheet C)
    (live : (J : Set ℝ) ⊆ C.model.axes) (size : 7 ≤ J.card) (hi : i ≤ reach J) (hne : p ≠ ℓ)
    (γ : Dial (discι p) T) (M : FRep T) (hm : Admissible {ℓ} M.obj) :
    QuasiIsoAt (((ratDisc p).station γ M).evalC .f D J) i := by
  let u : Bench C J p := ⟨.disc,live⟩
  let X := (ratDisc p).station γ M
  have a : Lit u X (discView p) :=
    ⟨rfl,ratDisc_tags _,fun e => Node.Agree.disc_iff.mp e⟩
  exact a.quasi Function.surjective_id disc_range
    (Deck.sourceGood_disc X.M.obj (discι p) (discEmb_injective _ _))
    size hne hm hi

end Flash
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute
