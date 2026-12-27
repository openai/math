module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Room.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Contract
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore

/-!
# The expanded compact-support fiber

We use the sum of the two maps rather than the difference (sign convention on
local Galois cochains).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}

namespace Trial

open Limits SharedCat Common _root_.CochainComplex CochainComplex Room _root_.HomologicalComplex HomologicalComplex

variable (T : Trial C) (M : T.Rep)

abbrev view : T.Array M ⟶ T.Row M arch := (T.tiles M).π T.high
abbrev Bottom := kernel (T.view M)
abbrev enter : T.Bottom M ⟶ T.Array M := kernel.ι _

abbrev FinP := {v : FPlace ℚ // v.p ∈ T.S}

abbrev low (v : T.FinP) : T.Region := Common.SPlace.finite v.val v.property

lemma low_injective : Function.Injective T.low :=
  fun _ _ e => Subtype.ext (Place.finite.inj (congrArg Subtype.val e))

lemma low_ne (v : T.FinP) : T.low v ≠ T.high := by
  intro e
  have bad : Place.finite v.val = arch := congrArg Subtype.val e
  cases bad

lemma split_places (w : T.Region) : (∃ v, w = T.low v) ∨ w = T.high := by
  rcases w with ⟨v | v, hv⟩
  · exact .inl ⟨⟨v,hv⟩,rfl⟩
  · exact .inr rfl

def bank (v : T.FinP) : T.Row M (T.low v) ⟶ T.Bottom M :=
  kernel.lift _ ((T.tiles M).ι (T.low v)) ((T.tiles M).ι_π_ne (T.low_ne v))

@[reassoc] lemma bank_enter (v : T.FinP) :
    T.bank M v ≫ T.enter M = (T.tiles M).ι (T.low v) := by
  rw [bank,enter,kernel.lift_ι]

def vault : Parts (fun v => T.Row M (T.low v)) (T.Bottom M) :=
  Parts.ofMono (T.bank M) (fun v => T.enter M ≫ (T.tiles M).π (T.low v))
    (fun v => by rw [bank_enter_assoc,Parts.ι_π])
    (fun h => by rw [bank_enter_assoc,Parts.ι_π_ne _ (T.low_injective.ne h)])
    .finite
    (fun _ _ e => (cancel_mono (T.enter M)).mp ((T.tiles M).π_ext fun w => by
      rw [Category.assoc,Category.assoc]
      rcases T.split_places w with ⟨v,rfl⟩ | k
      · exact e v
      · rw [k,show T.enter M ≫ (T.tiles M).π T.high = 0 from kernel.condition (T.view M),
          comp_zero,comp_zero]))


abbrev station (v : Place ℚ) := T.atlas.L M v

abbrev Local (v : T.FinP) := T.D.CW.obj (T.station M (T.low v)).ambient

abbrev Calls := ∏ᶜ T.Local M

open scoped Classical in
def phones : Parts (T.Local M) (T.Calls M) := Parts.product .finite

abbrev answer (v : T.FinP) : T.Local M v ⟶ T.Row M (T.low v) :=
  T.atlas.laurentEval T.D T.J M (T.low v)

def relay : T.Calls M ⟶ T.Bottom M :=
  (T.phones M).diag (T.vault M) (T.answer M)

def hear : T.Calls M ⟶ T.Array M := T.relay M ≫ T.enter M

lemma hear_high : T.hear M ≫ T.view M = 0 := by
  rw [hear,Category.assoc,enter,kernel.condition,comp_zero]

lemma hear_low (v : T.FinP) :
    T.hear M ≫ (T.tiles M).π (T.low v) =
      (T.phones M).π v ≫ T.answer M v := by
  rw [hear,Category.assoc]
  exact (T.phones M).diag_π (T.vault M) _ v

@[reassoc] lemma ι_hear (v : T.FinP) :
    (T.phones M).ι v ≫ T.hear M = T.answer M v ≫ (T.tiles M).ι (T.low v) := by
  rw [hear,relay,Parts.ι_diag_assoc]
  congr 1
  exact T.bank_enter M v

abbrev Total := Hall (T.spread M) (T.hear M)

/-- Classes on the expanded fiber. -/
abbrev V := (T.Total M).homology 1

abbrev listen : T.Total M ⟶ mappingFiber (T.jump M arch) :=
  Room.forgetTo _ _ (T.spread_tile M T.high) (T.hear_high M)

def channelParts (i : ℤ) : Parts (fun v => (T.Local M v).homology i) ((T.Calls M).homology i) :=
  (T.phones M).map (homologyFunctor _ _ i)

private lemma mono_relay (i : ℤ)
    (h : ∀ v, Mono (homologyMap (T.answer M v) i)) :
    Mono (homologyMap (T.relay M) i) := by
  refine Preadditive.mono_of_cancel_zero _ (fun x hx =>
    (T.channelParts M i).π_ext fun v => ?_)
  change x ≫ homologyMap ((T.phones M).π v) i = _
  rw [zero_comp,← cancel_mono (homologyMap (T.answer M v) i),Category.assoc,
    ← homologyMap_comp,← (T.phones M).diag_π (T.vault M) (T.answer M)]
  rw [← relay,homologyMap_comp,← Category.assoc,hx,zero_comp,zero_comp]

private lemma iso_relay (i : ℤ)
    (h : ∀ v, IsIso (homologyMap (T.answer M v) i)) :
    IsIso (homologyMap (T.relay M) i) := by
  let p : Parts (fun v => (T.Row M (T.low v)).homology i) ((T.Bottom M).homology i) :=
    (T.vault M).map (homologyFunctor _ _ i)
  refine (T.channelParts M i).isIso_diag p
    (fun v => asIso (homologyMap (T.answer M v) i)) (fun v => ?_)
  change homologyMap ((T.phones M).ι v) i ≫ _ =
    homologyMap (T.answer M v) i ≫ homologyMap ((T.vault M).ι v) i
  rw [← homologyMap_comp, ← homologyMap_comp, relay, Parts.ι_diag]

private lemma relay_zero (s : T.Standing) :
    IsIso (homologyMap (T.relay M) 0) :=
  T.iso_relay M _ fun v => (T.atlas.isIso_laurentAlpha_iff ..).mp (s.h0 M (T.low v))

lemma mono_listen (s : T.Standing) :
    Mono (homologyMap (T.listen M) 1) := by
  have := T.relay_zero M s
  apply Room.mono_forget _ _ _ _ (T.enter M) (T.relay M) rfl (.kernel _) 0 1 rfl inferInstance
  exact T.mono_relay M _ fun v => (T.atlas.mono_laurentAlpha_iff ..).mp (s.h1 M (T.low v))

lemma iso_listen (s : T.Standing) :
    IsIso (homologyMap (T.listen (mu₁ T.two)) 1) := by
  have := T.mono_listen (mu₁ T.two) s
  have := T.iso_relay (mu₁ T.two) 1 fun v =>
    (T.atlas.isIso_laurentAlpha_iff ..).mp (s.iso (T.low v))
  have := Room.epi_forget _ _ (T.spread_tile _ T.high) (T.hear_high (mu₁ T.two))
    (T.enter _) (T.relay _) rfl (.kernel _) 1 inferInstance
  exact isIso_of_mono_of_epi _

lemma array_neg : IsZero ((T.Array M).X (-1)) := by
  refine (((T.tiles M).map (eval _ _ (-1))).isZero_iff).mpr (fun w => ?_)
  change IsZero ((T.Row M w).X (-1))
  rw [IsZero.iff_id_eq_zero]
  exact faceCochain.π_ext _ _ _ (fun s h => by
    have := Finset.card_pos.mpr s.prop.2
    omega)

lemma calls_neg : IsZero ((T.Calls M).X (-1)) := by
  refine (((T.phones M).map (eval _ _ (-1))).isZero_iff).mpr (fun v => ?_)
  exact T.D.PW.map_isZero (CRep.ambient_isZero_neg (by decide))

lemma mono_d (s : T.Standing) : Mono ((T.Total M).d 0 1) := by
  have := T.relay_zero M s
  have := T.mono_jump M arch
  exact Room.mono_d (T.jump M arch) _ (T.spread_tile _ T.high) (T.hear_high M)
    (T.enter _) (T.relay _) rfl (T.array_neg M) (T.calls_neg M)
    (by infer_instance) (by infer_instance) (by infer_instance)

/-! ## The price via the two connecting maps -/

abbrev native (v : T.FinP) (i : ℤ) :
    T.D.PW.obj ((M.obj.loc T.atlas.ref (T.low v)).H i) ≅ (T.Local M v).homology i :=
  have := Atlas.loc_quasiIso T.atlas.ref (T.low v) (M.obj.loc T.atlas.ref _)
  let e := sourceIso T.D.PW ((M.obj.loc T.atlas.ref (T.low v)).ambientRes (T.atlas.ref.loc _)) i
  e

def client (i : ℤ) : T.D.PW.obj (T.atlas.uSrc M i) ≅ (T.Calls M).homology i :=
  (T.atlas.uParts T.D M i).diagIso (T.channelParts M i) (T.native M · i)

lemma client_u (i : ℤ) :
    (T.client M i).hom ≫ (extension (T.spread M) (T.hear M)).δ i =
      T.atlas.u T.D T.J M i := by
  let p := T.atlas.uParts T.D M i
  refine p.ι_ext (fun (v : T.FinP) => ?_)
  have j : p.ι v ≫ (T.client M i).hom =
      (T.native M v i).hom ≫ homologyMap ((T.phones M).ι v) i :=
    p.ι_diag (T.channelParts M i) (fun w => (T.native M w i).hom) v
  rw [← Category.assoc,j,← boundary,Category.assoc,
    ← homologyMap_comp_assoc,ι_hear, homologyMap_comp, Category.assoc,
    ← Category.assoc, T.atlas.ι_u]
  rfl

private theorem splice {D : Type*} [Category* D] [Abelian D] {A B C D' E : D}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D'} {d : D' ⟶ E}
    (x : ExactPair a b) (y : ExactPair b c) (z : ExactPair c d) :
    ∃ (i : cokernel a ⟶ C) (j : C ⟶ kernel d), IsSES i j := by
  refine ⟨cokernel.desc _ _ x.zero,kernel.lift _ _ z.zero, ?_,
    x.sc.exact_iff_mono_cokernel_desc.mp x.exact,z.sc.exact_iff_epi_kernel_lift.mp z.exact⟩
  rw [← exactPair_epi_comp_iff (cokernel.π a), ← exactPair_comp_mono_iff (kernel.ι d),
    cokernel.π_desc,kernel.lift_ι]
  exact y

lemma extension_V :
    ∃ (i : cokernel (T.atlas.u T.D T.J M 0) ⟶ T.V M)
      (j : T.V M ⟶ kernel (T.atlas.u T.D T.J M 1)), IsSES i j := by
  rw [← T.client_u, ← T.client_u]
  let e := extension (T.spread M) (T.hear M)
  refine splice ((exactPair_epi_comp_iff _).mpr (e.exact₁ 0))
    ((exactPair_comp_mono_iff (T.client M 1).inv).mpr (e.exact₂ 1))
    ((exactPair_iff (𝟙 _) (T.client M 1).inv (𝟙 _) ?_ ?_).mp (e.exact₃ 1)) <;> simp

lemma coins_V (s : T.Standing) {p} (hp : Stable.PrimaryAt p M) :
    plen (T.V M) = T.coins M := by
  obtain ⟨_,_,e⟩ := T.extension_V M
  obtain ⟨x,y⟩ := s.fin M hp
  have fin : FinLen (T.V M) := .X₂ e.shortExact x y
  rw [coins,cash,Atlas.T,add_mul,T.D.nlen_mul,T.D.nlen_mul,← ofReal_flen fin]
  exact congrArg ENNReal.ofReal (flen_shortExact e.shortExact x y)

lemma finite_V (s : T.Standing) {p} (hp : Stable.PrimaryAt p M) :
    FinLen (T.V M) := by
  rw [FinLen,T.coins_V M s hp]
  exact ENNReal.ofReal_ne_top

private lemma admits_parts {I : Type} [Finite I] (X : I → Actual C) {Y : Book C}
    (p : Parts (fun i => K.obj (X i)) Y) : AdmitsLen Y := by
  classical
  let q : Parts X (∏ᶜ X) := Parts.product .finite
  exact ⟨_, ⟨(q.map K).diagIso p (fun _ => .refl _)⟩⟩

lemma admits_cycles (s : T.Standing) {p} (hp : Stable.PrimaryAt p M) :
    AdmitsLen ((T.Total M).cycles 1) := by
  refine AdmitsLen.X₂ (Room.cycles _ (T.mono_d M s)).shortExact ?_
    (T.finite_V M s hp).admitsLen
  refine AdmitsLen.iso (.biprod ?_ (.of_isZero (T.array_neg M)))
    (mappingFiber.iso (door (T.spread M) (T.hear M)) 0 (-1) (by decide)).symm
  refine AdmitsLen.X₂ ((Room.inl_snd).f 0).shortExact
    (admits_parts _ (T.gridParts M)) ?_
  exact admits_parts (fun v => T.D.W.obj (((T.station M (T.low v)).ambient).X 0))
    ((T.phones M).map (eval _ _ 0))

/-! ## Coefficient functor -/

variable {M} {N P : T.Rep}

abbrev localF (v : T.FinP) :=
  ((finiteRep _).ι ⋙ CRep.resFunctor (GalS.loc T.S T.atlas.ref (T.low v))) ⋙
  CRep.ambientFunctor ℤ (T.atlas.ref.loc _) ⋙ T.D.CW

abbrev ringAt (v : T.FinP) (f : M ⟶ N) : T.Local M v ⟶ T.Local N v := (T.localF v).map f

def callMap (f : M ⟶ N) : T.Calls M ⟶ T.Calls N := Limits.Pi.map (T.ringAt · f)

@[reassoc] lemma call_π (f : M ⟶ N) (v : T.FinP) :
    T.callMap f ≫ (T.phones N).π v = (T.phones M).π v ≫ T.ringAt v f :=
  Pi.map_π _ _

abbrev postMap := T.atlas.placesFunctor T.D T.J

@[reassoc] lemma answer_map (f : M ⟶ N) (v : T.FinP) :
    T.answer M v ≫ T.rowMap (T.low v) f = T.ringAt v f ≫ T.answer N v :=
  T.atlas.laurentEval_naturality T.D T.J _ _

private theorem ambient_ses {F : Type} [Field F] [NumberField F] [Places F]
    {s : Finset Nat.Primes} {A B D : FRep (GalS F s)} {f : A ⟶ B} {g : B ⟶ D}
    (r : Ref F) (w : Place F) (h : FRep.SES f g) :
    IsSES ((f.hom.loc r w).ambient (r.loc w)) ((g.hom.loc r w).ambient (r.loc w)) :=
  (h.strict.loc r w).ambient _ (r.loc_injective _)

lemma call_ses {f : M ⟶ N} {g : N ⟶ P} (h : FRep.SES f g) :
    IsSES (T.callMap f) (T.callMap g) :=
  IsSES.pi fun v =>
    (ambient_ses T.atlas.ref (T.low v) h).map T.D.CW

@[reassoc] lemma post_π (f : M ⟶ N) (w : T.Region) :
    T.postMap.map f ≫ (T.tiles N).π w = (T.tiles M).π w ≫ T.rowMap w f :=
  T.atlas.placesMap_π T.D T.J f w

lemma call_hear (f : M ⟶ N) :
    T.callMap f ≫ T.hear N = T.hear M ≫ T.postMap.map f := by
  refine (T.tiles N).π_ext fun w => ?_
  rw [Category.assoc,Category.assoc,post_π,← Category.assoc (T.hear M)]
  rcases T.split_places w with ⟨v,rfl⟩ | rfl
  · rw [hear_low,call_π_assoc,hear_low,Category.assoc,T.answer_map f v]
    rfl
  · exact (show T.callMap f ≫ T.hear N ≫ T.view N = (_ ≫ T.view M) ≫ _ from
      by rw [hear_high,hear_high,comp_zero,zero_comp])

abbrev gateMap (f : M ⟶ N) :=
  biprod.map ((T.atlas.meroFunctor T.D T.J).map f) (T.callMap f)

lemma door_map (f : M ⟶ N) :
    T.gateMap f ≫ door (T.spread _) (T.hear _) =
      door (T.spread _) (T.hear _) ≫ T.postMap.map f := by
  apply biprod.hom_ext'
  · simp [gateMap,door]
    exact T.atlas.loc_naturality T.D T.J f
  · simp [gateMap,door,call_hear]

def totalMap (f : M ⟶ N) : T.Total M ⟶ T.Total N :=
  mappingFiber.map _ _ _ _ (T.door_map f)

lemma call_id : T.callMap (𝟙 M) = 𝟙 _ :=
  (T.phones M).π_ext fun v => by
    rw [call_π,show T.ringAt v (𝟙 M) = 𝟙 _ from (T.localF v).map_id _,
      Category.comp_id,Category.id_comp]

lemma call_comp (f : M ⟶ N) (g : N ⟶ P) :
    T.callMap (f ≫ g) = T.callMap f ≫ T.callMap g :=
  (T.phones P).π_ext fun v => by
    rw [Category.assoc,call_π,call_π,call_π_assoc]
    exact congrArg ((T.phones M).π v ≫ ·)
      (show T.ringAt v _ = _ from (T.localF v).map_comp f g)

lemma call_add (f g : M ⟶ N) :
    T.callMap (f + g) = T.callMap f + T.callMap g :=
  (T.phones N).π_ext fun v => by
    rw [Preadditive.add_comp,call_π,call_π,call_π,← Preadditive.comp_add]
    congr 1
    exact (T.localF v).map_add

lemma gate_id : T.gateMap (𝟙 M) = 𝟙 _ := by
  rw [gateMap,CategoryTheory.Functor.map_id,call_id]
  apply biprod.hom_ext' <;> simp

lemma gate_comp (f : M ⟶ N) (g : N ⟶ P) :
    T.gateMap (f ≫ g) = T.gateMap f ≫ T.gateMap g := by
  unfold gateMap
  rw [Functor.map_comp,call_comp]
  apply biprod.hom_ext' <;> simp

lemma gate_add (f g : M ⟶ N) :
    T.gateMap (f + g) = T.gateMap f + T.gateMap g := by
  unfold gateMap
  rw [Functor.map_add,call_add]
  apply biprod.hom_ext' <;> simp

abbrev totalF : T.Rep ⥤ CochainComplex (Book C) ℤ where
  obj := T.Total
  map := T.totalMap
  map_id _ := by
    unfold totalMap
    refine Eq.trans ?_ (mappingFiber.map_id (door _ _))
    congr 1
    · exact T.gate_id
    · exact T.postMap.map_id _
  map_comp f g := by
    rw [totalMap,totalMap,totalMap,← mappingFiber.map_comp]
    congr 1
    · exact T.gate_comp f g
    · exact T.postMap.map_comp f g

instance : T.totalF.Additive where
  map_add := by
    intro M N f g
    change T.totalMap _ = T.totalMap _ + T.totalMap _
    rw [totalMap,totalMap,totalMap,← mappingFiber.map_add]
    congr 1
    · exact T.gate_add f g
    · exact T.postMap.map_add

lemma total_ses {f : M ⟶ N} {g : N ⟶ P} (h : FRep.SES f g) :
    IsSES (T.totalMap f) (T.totalMap g) :=
  mappingFiber.isSES_map ((T.atlas.mero_isSES T.D T.J h).biprod_map (T.call_ses h))
    (T.atlas.places_isSES T.D T.J h)

abbrev vMap (f : M ⟶ N) : T.V M ⟶ T.V N := homologyMap (T.totalMap f) 1

lemma v_exact {f : M ⟶ N} {g : N ⟶ P} (h : FRep.SES f g) :
    ExactPair (T.vMap f) (T.vMap g) := (T.total_ses h).exact₂ 1

lemma v_mono (s : T.Standing) {f : M ⟶ N} {g : N ⟶ P} (h : FRep.SES f g) :
    Mono (T.vMap f) :=
  ((T.total_ses h).exact₁' 0 1 rfl).mono_iff.mpr
    ((Room.h0 _ (T.mono_d _ s)).eq_of_src _ _)

lemma v_scale {f : M ⟶ N} {g : N ⟶ M} {n : ℕ} (h : f ≫ g = n • 𝟙 M) :
    T.vMap f ≫ T.vMap g = n • 𝟙 _ := by
  let F := T.totalF ⋙ homologyFunctor _ _ 1
  exact show F.map f ≫ F.map g = n • 𝟙 (F.obj M) from
    by rw [← F.map_comp,h,F.map_nsmul,F.map_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
