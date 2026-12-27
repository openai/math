module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Balcony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Projectivization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Rows

/-!
The projective bundle theorem in M.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate.M

variable {I : Type*} [Fintype I] {A A' : Obj} {B : I → Obj}

theorem Decomp.pre {p : ∀ i, M A (B i)} {p' : ∀ i, M A' (B i)} (h : Decomp p)
    {u : M A' A} (hu : u.IsIso) (e : ∀ i, u ≫ᵐ p i = p' i) : Decomp p' := by
  apply h.transport hu.inv (fun _ => IsIso.id _)
  intro i
  rw [Moves,← e,hu.cancel_inv_hom,comp_id]

end BSD.Plate.M

namespace BSD.P6.PathMark

open BSD.Plate Dia Character ProdCat


private theorem decomp_trivial {S T : QP ℚ} {E : VB S} {π : T ⟶ S} {H : VB T}
    {q : E.pull π ⟶ H} (P : E.Classifies π q)
    {r} (e : E ≅ VB.free S (Fin r)) :
    M.Decomp (fun i : Fin r => (P.line.c ^ i.val) ≫ᵐ M.of π) := by
  obtain ⟨t,k,h⟩ := P.product e
  let u := QP.prodLift π t ≫ swap S (Space r)
  have : IsIso u := by unfold u; infer_instance
  have m : (M.of u).IsIso := ⟨M.of (inv u),by rw [← M.of_comp]; simp,by rw [← M.of_comp]; simp⟩
  have s : (M.of u).Sync P.line.c (Space.coat r S) := by
    rw [M.Sync,M.Moves,Space.coat,M.of_mult,← M.assoc,← M.of_comp]
    rw [show u ≫ fst _ _ = t from rfl,P.line.c_generated t h.iso]
  apply (Space.decomp r S).pre m
  intro i
  rw [Space.walls,Space.wall,(s.pow _).after,← M.of_comp]
  rfl

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}


namespace VRep

variable (G : VRep X) {r : ℕ}

/-- Tautological hyperplane operator on the projective bundle diagram. -/
abbrev h (D : Dia C) : M (D.map G.P) (D.map G.P) :=
  G.hyper_rank.c D

abbrev steps (D : Dia C) (i : Fin r) := (G.h D ^ i.val) ≫ᵐ D.mStep G.π

theorem pure_h (D : Dia C) : (G.h D).Pure 2 1 :=
  G.hyper_rank.pure_c D



theorem taut_steps (D : Dia (VR r)) :
    M.Decomp ((VR.taut r).steps (r:=r) D) := by
  let F := VR.taut r
  exact decomp_bundle F.π F.classifies.arrow_pb F.steps
    (fun d i => ⟨_,_, ((F.pure_h d).pow i.val).comp (d.pure_step F.π)⟩)
    (fun f i => ((F.hyper_rank.c_nat f).pow i.val).comp (step_nat f F.π))
    (fun A e => decomp_trivial (F.classifies A) e) D

namespace Rank

variable {G} (g : G.Rank r)

/-- Projective decomposition. -/
def balcony (g : G.Rank r) (D : Dia C) :
    Balcony (D.map X) (D.map G.P) r where
  π := D.mStep G.π
  h := G.h D
  pure_π := D.pure_step _
  pure_h := G.pure_h D
  decomp := taut_steps (D.map (G.lift g))

theorem balcony_pre (K : J ⥤ C) (D : Dia J) :
    (g.pre K).balcony D = g.balcony (D.map K) := rfl

theorem balcony_nat {D E : Dia C} {k} (f : D.Hom E k) :
    (g.balcony D).Map (g.balcony E) (f.map X).m (f.map G.P).m :=
  ⟨step_nat f _,G.hyper_rank.c_nat f⟩


theorem balcony_seat {L : VRep X} (l : L.Rank 1) (u : X ⟶ G.P)
    (d : u ≫ G.π = 𝟙 _) (e : L ≅ G.hyper.pull u) (D : Dia C) :
    (g.balcony D).Seat (l.c D) (D.mStep u) :=
  ⟨show D.mStep u ≫ᵐ D.mStep G.π = 1 by rw [← step_comp,d,step_id]; rfl,
    l.c_step G.hyper_rank u e D⟩

theorem balcony_c {L : VRep X} (l : L.Rank 1) (D : Dia C) :
    (g.balcony D).Map (g.balcony D) (l.c D) ((l.pull G.π).c D) :=
  ⟨(l.c_pull G.π D).flip,(l.pull G.π).c_commute D G.hyper_rank⟩

include g in
theorem epi_balcony (hr : 0 < r) (D : Dia C) : (D.mStep G.π).Epi :=
  (g.balcony D).epi hr

abbrev coef (D : Dia C) (i : Fin r) := (g.balcony D).coef i
abbrev segre (D : Dia C) := (g.balcony D).segre
abbrev chi (D : Dia C) := (g.balcony D).chi

theorem segre_deg (D : Dia C) : (g.segre D).KDeg 0 :=
  (g.balcony D).segre_deg

theorem segre_nil (D : Dia C) : IsNilpotent (1-g.segre D) :=
  (g.balcony D).segre_nil

theorem chi_deg (D : Dia C) : (g.chi D).KDeg 0 :=
  (g.balcony D).chi_deg


theorem coef_val {L : VRep X} (l : L.Rank 1) {q : G ⟶ L}
    (s : Surj q) (D : Dia C) :
    Diff.val (g.coef D) (l.c D) = (l.c D).helix := by
  obtain ⟨u,d,⟨e⟩⟩ := G.classifies.section_exists l s
  exact (g.balcony_seat l u d e D).eval (l.pure_c D).nilpotent₂

end Rank

theorem rank_freeFin (X : C ⥤ QP ℚ) (n : ℕ) : (free X (Fin n)).Rank n := by
  simpa using free_rank X (Fin n)

theorem free_h (X : C ⥤ QP ℚ) (n : ℕ) (D : Dia C) :
    ((free X (Fin n)).h D)^n = 0 := by
  let F := free X (Fin n)
  obtain ⟨t,p⟩ := ps_lift F.hyper_rank (I:=Fin n) F.classifies.surj
  exact F.hyper_rank.c_pow_zero D t (p.iso F.classifies.surj) le_rfl

end VRep

namespace Character

theorem tautRank (r : ℕ) : (VR.taut r).Rank r := fun A => A.rank

def coeff {r} (i : Fin r) : Staff (VR.U r) where
  op D := (tautRank r).coef D i
  natural f := ((tautRank r).balcony_nat f).coef i

def segreStaff (r : ℕ) : Staff (VR.U r) where
  op := (tautRank r).segre
  natural f := ((tautRank r).balcony_nat f).segre

def chiStaff (r : ℕ) : Staff (VR.U r) where
  op := (tautRank r).chi
  natural f := ((tautRank r).balcony_nat f).chi (f.map _).pure_m.weight

end Character


namespace VRep.Rank

variable {r : ℕ} {G : VRep X} (g : G.Rank r)

theorem segre_nat {D E : Dia C} {k} (f : D.Hom E k) :
    (f.map X).m.Sync (g.segre D) (g.segre E) :=
  (segreStaff r).tag_nat g f

theorem segre_pre (K : J ⥤ C) (D : Dia J) :
    (g.pre K).segre D = g.segre (D.map K) := rfl

theorem segre_step {H : VRep Y} (h : H.Rank r) (u : X ⟶ Y)
    (e : G ≅ H.pull u) (D : Dia C) :
    (D.mStep u).Sync (g.segre D) (h.segre D) :=
  (segreStaff r).tag_step g h u e D

theorem segre_pull (u : Y ⟶ X) (D : Dia C) :
    (D.mStep u).Sync ((g.pull u).segre D) (g.segre D) :=
  (segreStaff r).tag_pull g u D

theorem segre_iso {H : VRep X} (h : H.Rank r) (e : G ≅ H) (D : Dia C) :
    g.segre D = h.segre D :=
  (segreStaff r).tag_iso g h e D


theorem coef_step {H : VRep Y} (h : H.Rank r) (u : X ⟶ Y)
    (e : G ≅ H.pull u) (D : Dia C) (i : Fin r) :
    (D.mStep u).Sync (g.coef D i) (h.coef D i) :=
  (coeff i).tag_step g h u e D

theorem chi_nat {D E : Dia C} {k} (f : D.Hom E k) :
    (f.map X).m.Sync (g.chi D) (g.chi E) :=
  (chiStaff r).tag_nat g f

theorem chi_pre (K : J ⥤ C) (D : Dia J) :
    (g.pre K).chi D = g.chi (D.map K) := rfl

theorem chi_step {H : VRep Y} (h : H.Rank r) (u : X ⟶ Y)
    (e : G ≅ H.pull u) (D : Dia C) :
    (D.mStep u).Sync (g.chi D) (h.chi D) :=
  (chiStaff r).tag_step g h u e D

theorem chi_pull (u : Y ⟶ X) (D : Dia C) :
    (D.mStep u).Sync ((g.pull u).chi D) (g.chi D) :=
  (chiStaff r).tag_pull g u D

theorem chi_iso {H : VRep X} (h : H.Rank r) (e : G ≅ H) (D : Dia C) :
    g.chi D = h.chi D :=
  (chiStaff r).tag_iso g h e D


theorem segre_eq {s} (h : G.Rank s) (eq : r=s) (D : Dia C) :
    g.segre D = h.segre D := by cases eq; rfl

theorem chi_eq {s} (h : G.Rank s) (eq : r=s) (D : Dia C) :
    g.chi D = h.chi D := by cases eq; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Rank
