module

public import OAI.CategoryTheory.Langlands.DockPort
public import OAI.NumberTheory.Langlands.AR.Tariff.TariffStable

/-!
# The local ports in a Sylvester realization

Any abelian realization of the stabilized rank provides row and exact local
functors. Passive transitions on realizations are compatible with the ports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Tariff

open CategoryTheory.Langlands

open scoped Ac

variable {I V Ω : Type} {n : I → ℝ} (p : Tariff n V)
    {L : Panel.Law Ω}
    {C C' : Ac.{0}} [Abel C] [Measured C] [Abel C'] [Measured C']

def port (R : AR n) (v : V) : Dock.Port (p.W R) v := Classical.ofNonempty

abbrev put (R : AR n) (v : V) := (p.port R v).put

@[instance_reducible]
def depot {R : AR n} (M : AF (p.cat R) C) : p.Depot R where
  C := C
  base v := (p.put R v).seq M
  showRow := (p.hull R).seq M
  read v := ((p.port R v).counit.pre (p.hull R)).post M

section Stable

variable [Fintype V] {Z : Ladder n Ω} (h : Z.Good L) (i : ℕ)

def Exhibits (M : AF (p.cat (Z.R i)) C) : Prop :=
  ∀ ⦃X Y⦄ (f : Mor X Y), (len C).rk (M.map f) = (p.stable h i).rank f

theorem rank_put (v : V) {X Y} (f : Mor X Y) :
    (p.stable h i).rank ((p.put (Z.R i) v).map f) = n (p.e v) * (len _).rk f := by
  let r := p.port (Z.R i) v
  let e := r.idLoc
  let g := r.put.map f
  have main : (len _).rk ((p.loc (Z.R i) v).map g) = (len _).rk f := by
    have sq : (p.loc (Z.R i) v).map g ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ f :=
      e.natural f
    rw [← Length.rk_seq_monic _ _ (e.app Y).hom_monic, sq, Length.rk_epic_seq _ (e.app X).hom_epic]
  rw [ImageCost.rank, p.stable_local h i _ (r.supp Y).rowZero]
  change p.sum (fun w => (len _).rk ((p.loc (Z.R i) w).map g)) = _
  rw [sum, Finset.sum_eq_single v]
  · rw [main]
  · intro w _ hne
    rw [((r.supp X).off hne).eq_from ((p.loc (Z.R i) w).map g), Length.rk_zero, mul_zero]
  · simp

variable {M : AF (p.cat (Z.R i)) C} (hM : p.Exhibits h i M)
include hM

theorem span_rank {X} (D : p.Bundle (Z.R i) X) :
    rk ((p.depot M).span D) = (p.stable h i).cost (p.hull (Z.R i) X) D := by
  obtain ⟨_, g, hD, hg⟩ := Dock.Port.stack (p.port _) (X := p.hull (Z.R i) X) D M
  have him : ImageCost.image (p.loc _) g = D := funext hD
  have hr : (M.map g).range = (p.depot M).span D := hg
  rw [← hr]
  change (len C).rk (M.map g) = _
  rw [hM, ImageCost.rank, him]

theorem model_len (Y) : len C (M Y) = (p.stable h i).cost Y ⊤ := by
  have e : ImageCost.image (p.loc (Z.R i)) (aid Y) = ⊤ := by
    funext v
    rw [ImageCost.image, AF.map_aid, Mor.range_aid]; rfl
  rw [← Length.rk_aid, ← M.map_aid, hM, ImageCost.rank, e]

theorem realizes : p.Realizes Z i (p.depot M) where
  scales v := (AF.scales_iff_rk ((Z.R i).n_pos _).le).mpr fun _ _ f =>
    (hM _).trans (p.rank_put h i v f)
  span_top X := by
    apply (len_faithful _).sb_eq le_top
    rw [Length.sb_top]
    exact (p.span_rank h i hM ⊤).trans (p.model_len h i hM _).symm
  value D := by rw [p.span_rank h i hM]; exact p.value_hull h i D

end Stable

variable {R S : AR n} {P : Passive Ω R S} (hp : P.Valid L) (v : V)

theorem supported_up (X) (hx : Dock.Supported v X) : Dock.Supported v (p.up hp X) :=
  ⟨P.row.map_isZero hx.rowZero, fun {_} hn => (P.loc _).map_isZero (hx.off hn)⟩

def arrival :
    AI ((P.loc (p.e v)).seq ((p.put S v).seq (p.loc S v)))
      ((p.put R v).seq ((p.up hp).seq (p.loc S v))) :=
  ((p.port S v).idLoc.pre (P.loc (p.e v))).trans
    (((p.port R v).idLoc.post (P.loc (p.e v))).symm)

def putIso : AI ((P.loc (p.e v)).seq (p.put S v)) ((p.put R v).seq (p.up hp)) :=
  Dock.Supported.ai (fun _ => (p.port S v).supp _)
    (fun _ => p.supported_up hp v _ ((p.port R v).supp _)) (p.arrival hp v)

theorem putIso_map (X) : (p.loc S v).map ((p.putIso hp v).app X).hom =
    ((p.port S v).idLoc.app (P.loc (p.e v) X)).hom ≫ₐ
      (P.loc (p.e v)).map ((p.port R v).idLoc.app X).inv := by
  rw [putIso, Dock.Supported.ai_map]; rfl

theorem put_play (g) (X) :
    (p.put S v).map ((P.locOp (p.e v) g).app X) ≫ₐ ((p.putIso hp v).app X).hom =
      ((p.putIso hp v).app X).hom ≫ₐ (p.play hp g).app (p.put R v X) := by
  apply ((p.port S v).supp _).ext
  change (p.loc S v).map _ = (p.loc S v).map _
  let a := P.locOp (p.e v) g
  have nat :
      (p.loc S v).map ((p.put S v).map (a.app X)) ≫ₐ
          ((p.port S v).idLoc.app (P.loc (p.e v) X)).hom =
        ((p.port S v).idLoc.app (P.loc (p.e v) X)).hom ≫ₐ a.app X :=
    (p.port S v).idLoc.natural (a.app X)
  rw [AF.map_seq, AF.map_seq, putIso_map, ← Mor.seq_assoc, nat, Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg _ (a.natural ((p.port R v).idLoc.app X).inv).symm

variable {M : AF (p.cat R) C} {N : AF (p.cat S) C'} {J : AF C C'}
    (a : Panel.Action Ω J) (e : AI ((p.up hp).seq N) (M.seq J))

def portBridge : Bridge P (p.depot M) (p.depot N) where
  J := J
  action := a
  iso v := ((p.putIso hp v).post N).trans (e.pre (p.put R v))

theorem portBridge_links (hs : J.Scales 1) (ha : a.Algebraic) (hr : a.Prices L)
    (he : ∀ g X, N.map ((p.play hp g).app X) ≫ₐ (e.app X).hom =
      (e.app X).hom ≫ₐ (a g).app (M X)) :
    (p.portBridge hp a e).Links L where
  scales := hs
  algebraic := ha
  prices := hr
  intertwine v g X := by
    let x := p.put R v X
    change N.map ((p.put S v).map ((P.locOp (p.e v) g).app X)) ≫ₐ
      N.map ((p.putIso hp v).app X).hom ≫ₐ (e.app x).hom =
        (N.map ((p.putIso hp v).app X).hom ≫ₐ (e.app x).hom) ≫ₐ (a g).app (M x)
    rw [← Mor.seq_assoc, ← N.map_seq, put_play, N.map_seq, Mor.seq_assoc, he, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.AR.Tariff
