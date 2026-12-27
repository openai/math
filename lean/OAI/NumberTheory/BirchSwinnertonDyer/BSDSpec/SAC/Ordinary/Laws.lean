module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Album.CommonTop
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Rebase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Levels
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! From album to ordinary section laws. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Ordinary

open Filter

lemma eventually_subset {s : Set Qbar} (hs : s.Finite) :
    ∀ᶠ E : P2.Level in atTop, s ⊆ (E.toIntermediateField : Set Qbar) := by
  apply (eventually_all_finite hs).mpr
  intro x _
  obtain ⟨E,h⟩ := P2.Level.exists_mem x
  exact (eventually_ge_atTop E).mono fun _ he => he h

lemma eventually_range {K : Type} [Field K] [NumberField K] (j : K →+* Qbar) :
    ∀ᶠ E : P2.Level in atTop, ∀ x, j x ∈ E.toIntermediateField := by
  let b := Module.finBasis ℚ K
  filter_upwards [eventually_subset (Set.finite_range (fun i => j (b i)))] with E he x
  rw [← b.sum_repr x,map_sum]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def,map_mul,show ∀ x, algebraMap ℚ K x = (x : K) from fun _ => rfl,map_ratCast]
    exact mul_mem (E.toIntermediateField.algebraMap_mem _) (he ⟨i,rfl⟩)

lemma eventually_extension (F : FieldOfWork) :
    ∀ᶠ E : P2.Level in atTop, F.K ≤ E.toIntermediateField :=
  (eventually_range F.K.val.toRingHom).mono fun _ h _ hx => h ⟨_,hx⟩


lemma covers : CoversProfiles := by
  intro F a ha
  obtain ⟨E,he⟩ := (eventually_extension F).exists
  let b (v : Place Qbar) := resPlace v F.K.val.toRingHom
  let f (w : BSD.Place E) := a (b (absolute (E.above w)))
  have hf : (Function.support f).Finite := by
    have hj : Function.Injective (fun x : BSD.Place ℚ => (x.abs : ℚ → ℝ)) :=
      fun _ _ h => BSD.Place.ext_abs (congrFun h)
    refine (((ha.image base).preimage hj.injOn).biUnion (fun x _ => E.finite_base x)).subset ?_
    intro w hw
    refine Set.mem_biUnion (x := w.below ℚ) ?_ rfl
    refine ⟨_,hw,?_⟩
    dsimp only
    rw [← E.base_above, ← base_absolute]
    exact funext (fun x => congrArg (absolute (E.above w)).val (map_ratCast F.K.val x))
  let g := Finsupp.ofSupportFinite f hf
  obtain ⟨p,hp⟩ := poles_surjective (P2.Pole.ofPlaces E g)
  have pin : Pin p := by rw [← poles_pin,hp]; exact P2.Pole.isPin_ofPlaces E g
  have hv (v : Place Qbar) : p.val (.inl v) = a (b v) := by
    obtain ⟨v,rfl⟩ := absolute.surjective v
    change poles p (.inl v) = _
    rw [hp,P2.Pole.ofPlaces_inl]
    have : b (absolute (E.above (v.res E))) = b (absolute v) := by
      apply Subtype.ext
      ext x
      let y : E := ⟨_,he x.prop⟩
      change (E.above _).abs y = v.abs y
      rw [res_abs,res_abs,E.res_above]
    exact congrArg a this
  refine ⟨⟨p,pin⟩, ?_, fun v w h => (hv v).trans
    (congrArg a (Subtype.ext (DFunLike.ext _ _ h)))⟩
  intro v w h
  exact (hv v).trans ((congrArg a (show b v = b w from
    Subtype.ext (DFunLike.ext _ _ h))).trans (hv w).symm)

lemma eventually_over (p : Pole) : ∀ᶠ E in atTop, Over p (work E) := by
  filter_upwards [(poles p).eventually_atLevel] with E h v w he
  obtain ⟨v,rfl⟩ := absolute.surjective v
  obtain ⟨w,rfl⟩ := absolute.surjective w
  refine h.place (x := v) (y := w) (BSD.Place.ext_abs fun x => ?_)
  rw [← res_abs, ← res_abs]
  exact he x

variable {I D : Type} {s : I → Slot}

lemma eventually_use (e : Expr (Marker s)) :
    ∀ᶠ E in atTop, e.UsesOnly (markerOver (work E)) := by
  induction e with
  | const => exact .of_forall fun _ => trivial
  | shift _ _ ih | scale _ _ _ ih => exact ih
  | inf _ _ ih jh | add _ _ ih jh => exact ih.and jh
  | atom m =>
    rcases m with d|⟨i,x⟩
    · exact eventually_over d.val
    · obtain ⟨s,h⟩ := Pencil.rational_finite x
      exact (eventually_subset s.finite_toSet).mono fun _ he => h _ he

lemma eventually_ready (c : Condition s) : ∀ᶠ E in atTop, Ready (work E) c :=
  (eventually_over _).and (eventually_use c.e)

lemma entries [Finite I] (G H : Bases s) :
    ∀ᶠ E : P2.Level in atTop, ∀ i, (G i).entries (H i) ⊆ (E.toIntermediateField : Set Qbar) :=
  eventually_all.mpr fun i => eventually_subset ((G i).entries_finite _)

lemma based [Finite I] : ∀ᶠ E in atTop, Based s (work E) :=
  eventually_all.mpr fun _ => eventually_range _

variable (M : Album) {u : P2.Factorial} (J : P2.Joint u)

theorem laws (hf : J.Full) : Laws u.u weights (jets J M) where
  covers := covers
  strict p s x t := by
    let s' := fun _ : Unit => s
    let hd : Pairwise fun i j => ¬ (s' i).Same (s' j) := by intro i j ne; exact (ne rfl).elim
    let G := M.gallery hd
    let := G.arith
    have h := J.displays G.s (fun i => hf.geom _ (G.geom i)) (poles p)
    have hc := P2.Diagonal.continuous_jet h G.pos (i := ()) (M.mark s x)
    have hs := (P2.Score.continuousAt_level_iff _ t).mp hc.continuousAt
    exact hs
  geometry P := by
    obtain ⟨G,hG⟩ := P.encoding_exists
    exact ⟨P.deg_pos,P.zeros_deg,_,hG⟩
  field s G p c := by
    choose K hK using fun i => (s i).P.encoding_exists
    obtain ⟨E,h₁,h₂,h₃,h₄⟩ := ((based (s := s)).and ((eventually_over p.val).and
      ((eventually_all.mpr fun i => eventually_ready (c i)).and (entries G (fun i => (K i).splitting))))).exists
    refine ⟨work E,h₁,h₂,h₃, fun i =>
      (G i).over _ ((hK i).mono ?_) (h₄ i)⟩
    rintro _ ⟨x,rfl⟩
    exact h₁ i x
  lengths {I D} _ _ s hd G p c h z hz F _ hp hc hg := by
    let := Fintype.ofFinite I
    obtain ⟨E,he,gh,hg',great⟩ := ((eventually_extension F).and
      ((entries G (M.split s)).and ((entries (M.split s) G).and
        (M.eventually_greatest hd J hf p c h z hz)))).exists
    rw [rates_eq _ _ hg' gh (M.slow s u E) hp hc] at great
    exact descend he hg hp hc great

end Ordinary
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
