module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.PatchMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film

/-!
# Routes

A route between strips is a move between good strips. Routes compose
and add; also they support shifting, summing and multiplying. We show
all structural routes required for priced seams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Filter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I : Type} {S : Specs I}
variable [Rows C] {L : LabelCat C S.sensors} [L.Law] {A B : Row L.cat}

namespace Projection

lemma sumDiag (h : A.Same B) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    Patch.SumDiag
      (P.map A h.sum bip.inl) (P.map B h.sum bip.inr)
      (P.map h.sum A bip.fst) (P.map h.sum B bip.snd) := by
  filter_upwards [map_seq A h.sum A bip.inl bip.fst,
    map_seq A h.sum B bip.inl bip.snd, map_seq B h.sum A bip.inr bip.fst,
    map_seq B h.sum B bip.inr bip.snd] with i ll lr rl rr P
  constructor
  · rw [← ll]; simp [Row.Same.sum, P.map_aid]
  · rw [← lr]; simp [Row.Same.sum]
  · rw [← rl]; simp [Row.Same.sum]
  · rw [← rr]; simp [Row.Same.sum, P.map_aid]

lemma map_hom_inv (e : A.Iso B) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    P.map A B e.hom ≫ₛ P.map B A e.inv = .id _ := by
  filter_upwards [map_seq A B A e.hom e.inv] with i z P
  rw [← z]
  simp [P.map_aid]

end Projection

namespace Film
variable {D A' B' : Row L.cat} {F : Film L}
variable {x : F.Strip A} {y : F.Strip B} {z : F.Strip D}
variable {x' : F.Strip A'} {y' : F.Strip B'}
variable {f : Mor A.obj B.obj} {g : Mor B.obj D.obj} {f' : Mor A'.obj B'.obj}
variable (hv : F.Lawful)

lemma Lawful.valid (hv : F.Lawful) : ∀ᶠ i in F.U.f, (F.tariff i).K.Valid :=
  hv.tariff.mono fun _ => Tariff.Lawful.valid

namespace Strip

theorem ext {x y : F.Strip A} (h : ∀ i, x.patch i = y.patch i) : x = y := by
  cases x; cases y
  exact congrArg _ (funext h)

theorem shift_zero (x : F.Strip A) : x.shift 0 = x :=
  ext fun i => by simp [shift, Patch.shift_zero]

theorem shift_shift (x : F.Strip A) (s t) :
    (x.shift s).shift t = x.shift (s+t) :=
  ext fun i => by simp [shift, Patch.shift_shift, mul_add]

theorem mul_shift (x : F.Strip A) (y : F.Strip B) (s t) :
    (x.shift s).mul (y.shift t) = (x.mul y).shift (s+t) :=
  ext fun i => by
    simp only [mul, shift, Patch.shift_tensor_shift, mul_add]
    rfl

structure Route (x : F.Strip A) (f : Mor A.obj B.obj) (y : F.Strip B) : Prop where
  src : x.Good
  tgt : y.Good
  move : x.Move f y

theorem Route.add {g} (hf : x.Route f y) (hg : x.Route g y) : x.Route (f+g) y := by
  obtain ⟨m,hm⟩ := hf.move
  obtain ⟨n,hn⟩ := hg.move
  exact ⟨hf.src, hf.tgt, _, (hm.and hn).mono fun i hi => by rw [map_add]; exact hi.1.add hi.2⟩

theorem Good.shift (hx : x.Good) (t) : (x.shift t).Good :=
  Eventually.mono hx fun _ h => h.shift _

theorem Good.act (hx : x.Good) (e : A.Iso B) : (x.act e).Good :=
  Eventually.mono hx fun _ h => h.act ..

include hv

theorem Good.origin (A : Row L.cat) : (F.origin A).Good :=
  hv.fits.mono fun _ h => Patch.origin_good (h.ok A.lBase)

theorem Good.sum (hx : x.Good) (hy : y.Good) (h : A.Same B) : (x.sum h y).Good := by
  filter_upwards [hv.valid, hx, hy] with i hi hx hy
  exact hx.sum hy hi ..

theorem Good.mul (hx : x.Good) (hy : y.Good) : (x.mul y).Good := by
  filter_upwards [hv.valid, hx, hy] with i hi hx hy
  exact (hx.tensor hy hi).act ..

namespace Route

theorem id (hx : x.Good) : x.Route (aid _) x := by
  refine ⟨hx,hx,1,?_⟩
  filter_upwards [hv.valid,hx] with i hi hx
  rw [Projection.map_aid]
  exact .id hi hx

theorem zero (hx : x.Good) (hy : y.Good) : x.Route 0 y := by
  refine ⟨hx,hy,0,?_⟩
  filter_upwards [hv.valid,hx,hy] with i hi hx hy
  rw [map_zero]
  exact .zero hi hx hy _

theorem seq (hf : x.Route f y) (hg : y.Route g z) : x.Route (f ≫ₐ g) z := by
  obtain ⟨m,hm⟩ := hf.move
  obtain ⟨n,hn⟩ := hg.move
  refine ⟨hf.src,hg.tgt,m*n,?_⟩
  filter_upwards [hv.valid,hf.src,hf.tgt,hg.tgt,hm,hn, Projection.map_seq A B D f g] with
    i hi hx hy hz hf hg compose
  rw [compose]
  exact hf.seq hi hg hx hy hz

theorem shift (hf : x.Route f y) {s t : ℝ} (h : s ≤ t) : (x.shift s).Route f (y.shift t) := by
  obtain ⟨m,hm⟩ := hf.move
  refine ⟨hf.src.shift _,hf.tgt.shift _,m,?_⟩
  filter_upwards [hv.valid,hm] with i hi hf
  exact hf.shift hi (by gcongr; exact (hv.scale i).le)

theorem inl (h : A.Same B) (hx : x.Good) (hy : y.Good) :
    x.Route bip.inl (x.sum h y) := by
  refine ⟨hx, hx.sum hv hy h, 1, ?_⟩
  filter_upwards [hv.valid,hx,hy, Projection.sumDiag h] with i hi hx hy diag
  exact .inl hi hx hy (diag _)

theorem inr (h : A.Same B) (hx : x.Good) (hy : y.Good) :
    y.Route bip.inr (x.sum h y) := by
  refine ⟨hy, hx.sum hv hy h, 1, ?_⟩
  filter_upwards [hv.valid,hx,hy, Projection.sumDiag h] with i hi hx hy diag
  exact .inr hi hx hy (diag _)

theorem fst (h : A.Same B) (hx : x.Good) (hy : y.Good) :
    (x.sum h y).Route bip.fst x := by
  refine ⟨hx.sum hv hy h, hx, 1, ?_⟩
  filter_upwards [hv.valid,hx,hy, Projection.sumDiag h] with i hi hx hy diag
  exact .fst hi hx hy (diag _)

theorem snd (h : A.Same B) (hx : x.Good) (hy : y.Good) :
    (x.sum h y).Route bip.snd y := by
  refine ⟨hx.sum hv hy h, hy, 1, ?_⟩
  filter_upwards [hv.valid,hx,hy, Projection.sumDiag h] with i hi hx hy diag
  exact .snd hi hx hy (diag _)

theorem desc {f' : Mor A'.obj B.obj} (hf : x.Route f y) (hf' : x'.Route f' y)
    (h : A.Same A') : (x.sum h x').Route (bip.desc f f') y :=
  ((fst hv h hf.src hf'.src).seq hv hf).add ((snd hv h hf.src hf'.src).seq hv hf')

theorem lift {f' : Mor A.obj B'.obj} (hf : x.Route f y) (hf' : x.Route f' y')
    (h : B.Same B') : x.Route (bip.lift f f') (y.sum h y') :=
  (hf.seq hv (inl hv h hf.tgt hf'.tgt)).add (hf'.seq hv (inr hv h hf.tgt hf'.tgt))

theorem sum (hf : x.Route f y) (hf' : x'.Route f' y')
    (h : A.Same A') (k : B.Same B') :
    (x.sum h x').Route (bip.map f f') (y.sum k y') :=
  ((fst hv h hf.src hf'.src).seq hv hf).lift hv ((snd hv h hf.src hf'.src).seq hv hf') k

end Route

omit hv in
theorem along_mul (i) (hi : (F.tariff i).K.Valid) (hx : (x.patch i).Good) (hy : (y.patch i).Good) :
    ((x.patch i).tensor (y.patch i)).Along ((F.proj i).mul A B).hom ((x.mul y).patch i) :=
  Patch.Along.act hi (hx.tensor hy hi) (Space.Iso.hom_inv _) (Space.Iso.inv_hom _)

theorem Route.mul (hf : x.Route f y) (hf' : x'.Route f' y') :
    (x.mul x').Route (f ⊗ₐ f') (y.mul y') := by
  obtain ⟨m,hm⟩ := hf.move
  obtain ⟨n,hn⟩ := hf'.move
  refine ⟨hf.src.mul hv hf'.src,hf.tgt.mul hv hf'.tgt,1 * ((m*n)*1),?_⟩
  filter_upwards [hv.valid,hf.src,hf.tgt,hf'.src,hf'.tgt,hm,hn, Projection.mul_nat A B A' B' f f'] with
    i hi hx hy hx' hy' hf hf' square
  have a := (along_mul i hi hx hx').inv (Space.Iso.hom_inv _)
  have b := along_mul i hi hy hy'
  have h := a.hom.seq hi
    ((hf.tensor hi hf' hx hy hx' hy').seq hi b.hom a.tgt b.src b.tgt) a.src a.tgt b.tgt
  rwa [square, Space.Iso.inv_hom_seq] at h

def Both (x : F.Strip A) (e : A.Iso B) (y : F.Strip B) : Prop :=
  x.Route e.hom y ∧ y.Route e.inv x

omit hv in
theorem both_of_along {e : A.Iso B} (h : ∀ᶠ i in F.U.f,
    (x.patch i).Along ((F.proj i).map A B e.hom) (y.patch i)) : x.Both e y :=
  let hx := h.mono fun _ => Patch.Along.src
  let hy := h.mono fun _ => Patch.Along.tgt
  ⟨⟨hx, hy, 1, h.mono fun _ => Patch.Along.hom⟩,
   ⟨hy, hx, 1, (h.and (Projection.map_hom_inv e)).mono fun _ p => (p.1.inv (p.2 _)).hom⟩⟩

theorem both_act (hx : x.Good) (e : A.Iso B) : x.Both e (x.act e) := by
  apply both_of_along
  filter_upwards [hv.valid,hx, Projection.map_hom_inv e, Projection.map_hom_inv e.symm] with
    i hi hx hom_inv inv_hom
  exact Patch.Along.act hi hx (hom_inv _) (inv_hom _)

theorem both_assoc (hx : x.Good) (hy : y.Good) (hz : z.Good) :
    ((x.mul y).mul z).Both (.mulAssoc ..) (x.mul (y.mul z)) := by
  apply both_of_along
  filter_upwards [hv.valid,hx,hy,hz, Projection.assoc A B D] with i hi hx hy hz square
  have a := along_mul i hi hx hy
  have b := along_mul i hi hy hz
  apply (along_mul i hi a.tgt hz).of_seq hi
  apply (a.tensor hi (.id hi hz)).of_seq hi
  rw [square]
  exact (Patch.Along.assoc hi hx hy hz).seq hi
    (((Patch.Along.id hi hx).tensor hi b).seq hi (along_mul i hi hx b.tgt))

theorem both_braid (hx : x.Good) (hy : y.Good) :
    (x.mul y).Both (.mulComm ..) (y.mul x) := by
  apply both_of_along
  filter_upwards [hv.valid,hx,hy, Projection.braid A B] with i hi hx hy square
  apply (along_mul i hi hx hy).of_seq hi
  rw [square]
  exact (Patch.Along.braid hi hx hy).seq hi (along_mul i hi hy hx)

omit hv in
theorem along_unit (i) (hi : (F.tariff i).K.Valid) (fit : Fits (F.proj i) (F.tariff i).K) :
    (Patch.origin _ _).Along (F.proj i).unit.hom ((F.origin 1).patch i) :=
  Patch.Along.origin hi hi.unit (fit.ok 1) fit.unit

theorem both_lunit (hx : x.Good) :
    ((F.origin 1).mul x).Both (.oneMul _) x := by
  apply both_of_along
  filter_upwards [hv.valid,hv.fits,hx, Projection.lunit A] with i hi fit hx square
  have a := along_unit i hi fit
  apply (along_mul i hi a.tgt hx).of_seq hi
  apply (a.tensor hi (Patch.Along.id hi hx)).of_seq hi
  rw [square]
  exact Patch.Along.lunit hi hx

theorem both_runit (hx : x.Good) :
    (x.mul (F.origin 1)).Both (.mulOne _) x := by
  apply both_of_along
  filter_upwards [hv.valid,hv.fits,hx, Projection.runit A] with i hi fit hx square
  have a := along_unit i hi fit
  apply (along_mul i hi hx a.tgt).of_seq hi
  apply ((Patch.Along.id hi hx).tensor hi a).of_seq hi
  rw [square]
  exact Patch.Along.runit hi hx

theorem both_origin_mul (A B : Row L.cat) :
    ((F.origin A).mul (F.origin B)).Both (.refl _) (F.origin _) := by
  apply both_of_along
  filter_upwards [hv.valid,hv.fits,Good.origin hv A,Good.origin hv B] with i hi fit hx hy
  apply (along_mul i hi hx hy).of_seq hi
  change ((Patch.origin _ _).tensor (Patch.origin _ _)).Along
    (_ ≫ₛ (F.proj i).map _ _ (aid _)) _
  rw [Patch.origin_tensor, Projection.map_aid, Mat.seq_id]
  exact Patch.Along.origin hi (hi.tensor (fit.ok A.lBase) (fit.ok B.lBase))
    (fit.ok _) (fit.mul A.lBase B.lBase)

/-- Sufficient to check all-arrow routing (within a fixed pair) on single gates. -/
theorem Route.all (hx : x.Good) (hy : y.Good)
    (h : ∀ gate a, x.Route (L.single A.pure B.pure gate a) y)
    (f : Mor A.obj B.obj) : x.Route f y := by
  induction f using L.mor_induction A.pure B.pure with
  | zero => exact zero hv hx hy
  | add _ _ h h' => exact h.add h'
  | single gate a => exact h gate a

theorem Route.origin (A B : Row L.cat) (f : Mor A.obj B.obj) :
    (F.origin A).Route f (F.origin B) := by
  have hx := Good.origin hv A
  have hy := Good.origin hv B
  refine all hv hx hy (fun gate a => ⟨hx,hy,1,?_⟩) f
  filter_upwards [hv.valid,hv.fits,hx,hy, gate.allows] with i hi fit hx hy ⟨e,_,rep⟩
  rw [Projection.map_single, rep]
  simp only [Film.origin, Patch.origin_paired] at hx hy ⊢
  exact Patch.Move.paired_jump hi hx hy e.injective
    (Measurements.State.pull_bot _).symm (fun _ => rfl) (fit.map A.lBase B.lBase a)

theorem both_origin_sum (h : A.Same B) :
    ((F.origin A).sum h (F.origin B)).Both (.refl _) (F.origin _) := by
  constructor
  · have k := (Route.origin hv A h.sum bip.inl).desc hv (Route.origin hv B h.sum bip.inr) h
    erw [bip.desc, bip.total] at k
    exact k
  · have k := (Route.origin hv h.sum A bip.fst).lift hv (Route.origin hv h.sum B bip.snd) h
    erw [bip.lift, bip.total] at k
    exact k

end Strip

include hv

open Strip

lemma Strip.Uses.good (hu : x.Uses) : x.Good := by
  induction hu with
  | mk h => exact h.good
  | origin => exact Good.origin hv _
  | shift _ _ h => exact h.shift _
  | act _ _ h => exact h.act _
  | sum _ _ k h j => exact h.sum hv j k
  | mul _ _ h j => exact h.mul hv j

lemma Chart.good (x : F.Chart A) : x.strip.Good := x.uses.good hv

lemma Chart.route {x : F.Chart A} {y : F.Chart B} (h : F.moves x f y) :
    x.strip.Route f y.strip :=
  ⟨x.good hv,y.good hv,h⟩

lemma Lawful.stable : F.moves.Stable where
  sum_left h k z m := ((Chart.route hv m).sum hv (.id hv (z.good hv)) h k).move
  sum_right h k z m := ((Route.id hv (z.good hv)).sum hv (Chart.route hv m) h k).move
  mul_left _ z m := ((Chart.route hv m).mul hv (.id hv (z.good hv))).move
  mul_right _ z m := ((Route.id hv (z.good hv)).mul hv (Chart.route hv m)).move
  shift _ _ m := ((Chart.route hv m).shift hv le_rfl).move

lemma both_refl {x y : F.Strip A} (hy : y.Good) (h : x = y) : x.Both (.refl _) y := by
  subst x
  exact ⟨Route.id hv hy, Route.id hv hy⟩

lemma Lawful.structural (R : F.charts.Rel)
    (le : ∀ {A B} {x : F.charts A} {f} {y : F.charts B}, F.moves x f y → R x f y) :
    R.Structural := by
  have iso {A B} {x : F.charts A} {y : F.charts B} {e : A.Iso B}
      (w : x.strip.Both e y.strip) : R.Iso x e y := ⟨le w.1.move, le w.2.move⟩
  exact {
    origin := fun _ f => le (Route.origin hv _ _ f).move
    act := fun e x => iso (both_act hv (x.good hv) e)
    inl := fun h x y => le (Route.inl hv h (x.good hv) (y.good hv)).move
    inr := fun h x y => le (Route.inr hv h (x.good hv) (y.good hv)).move
    fst := fun h x y => le (Route.fst hv h (x.good hv) (y.good hv)).move
    snd := fun h x y => le (Route.snd hv h (x.good hv) (y.good hv)).move
    diag := fun x =>
      have hx := x.good hv
      le ((Route.inl hv .rfl hx hx).add (Route.inr hv .rfl hx hx)).move
    codiag := fun x =>
      have hx := x.good hv
      le ((Route.fst hv .rfl hx hx).add (Route.snd hv .rfl hx hx)).move
    mul_one := fun x => iso (both_runit hv (x.good hv))
    one_mul := fun x => iso (both_lunit hv (x.good hv))
    mul_comm := fun x y => iso (both_braid hv (x.good hv) (y.good hv))
    mul_assoc := fun x y z => iso (both_assoc hv (x.good hv) (y.good hv) (z.good hv))
    mul_origin := fun A B => iso (both_origin_mul hv A B)
    mul_shift := fun x y s t =>
      iso (both_refl hv (Chart.good hv _) (x.strip.mul_shift y.strip s t))
    shift_zero := fun x => iso (both_refl hv (x.good hv) x.strip.shift_zero)
    shift_shift := fun x s t =>
      iso (both_refl hv (Chart.good hv _) (x.strip.shift_shift s t))
    shift_mono := fun {_} x {_ _} h => le ((Route.id hv (x.good hv)).shift hv h).move
  }

end Film
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
