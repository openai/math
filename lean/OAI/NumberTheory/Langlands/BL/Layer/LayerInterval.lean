module

public import OAI.NumberTheory.Langlands.LocalBounded
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Layers and intervals

Subobjects of a layer correspond precisely to the intermediate lattices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BL.Layer

open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B D : FB C}
variable {L M N : BL B} {P Q : BL D} {x : Tube B}

theorem map_monic (R : Layer L M) (S : Layer P Q)
    {f : Tube B → Tube D} (hf : Tube.Bounded f) (h k)
    (hi : ∀ x ∈ L, f x ∈ Q → x ∈ M) : (R.map S hf h k).Monic := by
  rw [Mor.monic_iff]
  intro a
  obtain ⟨x, hx, rfl⟩ := R.onto a
  rw [map_cl _ _ _ _ _ x hx, S.ker (h x hx), R.ker hx]
  exact hi x hx

theorem map_epic (R : Layer L M) (S : Layer P Q)
    {f : Tube B → Tube D} (hf : Tube.Bounded f) (h k)
    (he : ∀ y ∈ P, ∃ x ∈ L, f x - y ∈ Q) : (R.map S hf h k).Epic := by
  intro a
  obtain ⟨y, hy, rfl⟩ := S.onto a
  obtain ⟨x, hx, e⟩ := he y hy
  exact ⟨R.cl x, (map_cl _ _ _ _ _ x hx).trans ((S.eq_iff (h x hx) hy).mpr e)⟩

variable (R : Layer L M)

/-- Inclusion into a layer. -/
def embed (S : Layer N M) (h : N ≤ L) : Mor S.obj R.obj :=
  S.map R (Tube.bounded_id B) (fun _ hx => h hx) (fun _ _ hx => hx)

theorem embed_cl (S : Layer N M) (h : N ≤ L) (hx : x ∈ N) :
    R.embed S h (S.cl x) = R.cl x :=
  map_cl _ _ _ _ _ x hx

theorem embed_monic (S : Layer N M) (h : N ≤ L) : (R.embed S h).Monic :=
  S.map_monic _ _ _ _ (fun _ _ hx => hx)

def project (T : Layer L N) (k : L ⊓ M ≤ N) : Mor R.obj T.obj :=
  R.map T (Tube.bounded_id B) (fun _ hx => hx) (fun _ hx hx' => k ⟨hx, hx'⟩)

theorem project_cl (T : Layer L N) (k : L ⊓ M ≤ N) (hx : x ∈ L) :
    R.project T k (R.cl x) = T.cl x :=
  map_cl _ _ _ _ _ x hx

theorem short (S : Layer N M) (T : Layer L N) (h : N ≤ L) (k : L ⊓ M ≤ N) :
    ShortExactA (R.embed S h) (R.project T k) where
  monic := R.embed_monic S h
  epic := by
    intro a
    obtain ⟨x, hx, rfl⟩ := T.onto a
    exact ⟨_, R.project_cl T k hx⟩
  exact := by
    intro a
    constructor
    · obtain ⟨x, hx, rfl⟩ := R.onto a
      rw [project_cl R T k hx, T.ker hx]
      exact fun hn => ⟨_, R.embed_cl S h hn⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨x, hx, rfl⟩ := S.onto b
      rw [embed_cl R S h hx, project_cl R T k (h hx), T.ker (h hx)]
      exact hx

def sb (h : N ≤ L) : Sb R.obj :=
  (R.embed (layer N M) h).range

theorem mem_sb (h : N ≤ L) (k : L ⊓ M ≤ N) (hx : x ∈ L) :
    R.cl x ∈ R.sb h ↔ x ∈ N := by
  let T := layer L N
  unfold sb
  rw [Mor.mem_range, ← (R.short _ T h k).exact, project_cl R T k hx, T.ker hx]

def lift (A : Sb R.obj) : BL B where
  has x := x ∈ L ∧ R.cl x ∈ A
  isBL := by
    obtain ⟨s, h⟩ := R.regular
    obtain ⟨t, hst, U, eU⟩ := L.exists_load_ge s
    obtain ⟨X, p, hp, e⟩ := (L.read t).exists_plot
    obtain ⟨f, hf⟩ := h.mono hst hp (fun a => (e _).mpr ⟨a, rfl⟩)
    refine ⟨t, ⟨_, Piece.isPiece_image hp (f.pull A)⟩, fun x => ?_⟩
    constructor
    · rintro ⟨hx, hA⟩
      obtain ⟨a, ha⟩ := (e _).mp ⟨x, hx, rfl⟩
      rw [hf a x hx ha.symm] at hA
      exact ⟨a, hA, ha⟩
    · rintro ⟨a, hA, ha⟩
      have hx : x ∈ L := by
        have hr := (e _).mpr ⟨a, ha⟩
        rw [eU, read_load] at hr
        rw [eU]; exact hr
      exact ⟨hx, by rw [hf a x hx ha.symm]; exact hA⟩

theorem mem_lift (A : Sb R.obj) : x ∈ R.lift A ↔ x ∈ L ∧ R.cl x ∈ A :=
  Iff.rfl

theorem inf_le_lift (A : Sb R.obj) : L ⊓ M ≤ R.lift A :=
  fun _ hx => ⟨hx.1, by rw [(R.ker hx.1).mpr hx.2]; exact A.zero_mem⟩

theorem lift_le (A : Sb R.obj) : R.lift A ≤ L :=
  fun _ hx => hx.1

theorem lift_sb (h : N ≤ L) (k : L ⊓ M ≤ N) : R.lift (R.sb h) = N :=
  BL.ext fun _ =>
    ⟨fun hx => (R.mem_sb h k hx.1).mp hx.2,
     fun hx => ⟨h hx, (R.mem_sb h k (h hx)).mpr hx⟩⟩

theorem sb_lift (A : Sb R.obj) : R.sb (R.lift_le A) = A :=
  Sb.ext fun a => by
    obtain ⟨x, hx, rfl⟩ := R.onto a
    rw [R.mem_sb _ (R.inf_le_lift A) hx, mem_lift, and_iff_right hx]

theorem lift_le_lift {A A' : Sb R.obj} : R.lift A ≤ R.lift A' ↔ A ≤ A' := by
  constructor
  · intro h a
    obtain ⟨x, hx, rfl⟩ := R.onto a
    exact fun ha => (h ⟨hx, ha⟩).2
  · exact fun h _ hx => ⟨hx.1, h hx.2⟩

def intervalIso (hm : M ≤ L) : Sb R.obj ≃o Set.Icc M L where
  toFun A := ⟨R.lift A, (le_inf hm le_rfl).trans (R.inf_le_lift A), R.lift_le A⟩
  invFun N := R.sb N.property.2
  left_inv := R.sb_lift
  right_inv N := Subtype.ext (R.lift_sb N.property.2 (inf_le_right.trans N.property.1))
  map_rel_iff' := lift_le_lift R

end OAI.NumberTheory.Langlands.BL.Layer
