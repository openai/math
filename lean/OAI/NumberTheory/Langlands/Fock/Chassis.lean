module

public import OAI.NumberTheory.Langlands.Fock.Rack
public import OAI.NumberTheory.Langlands.Fock.Ticket
import OAI.NumberTheory.Langlands.Fock.GrSym.Transfer

/-!
# Descending the exterior trunk
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable (P : Grade → Ac.{0}) (M : Grade → ℕ → Ac.{0})

structure Chassis where
  prod : GrMul P
  see : ∀ {v b}, .inr b ∈ v → AF (M v b) (P v)
  act : ∀ {u v w}, PCut u v w → ∀ {b}, .inr b ∈ v → BiAF (P u) (M v b) (M w b)

variable {P M}

namespace Chassis

structure Trim (A : Chassis P M) where
  sym : GrSym A.prod
  over {u v w} (p : PCut u v w) {b} (h : .inr b ∈ v) (X Y) :
    IsoA (A.see (p.right h) (A.act p h X Y)) (A.prod p X (A.see h Y))

@[instance_reducible]
def trunk {A : Chassis P M} (t : A.Trim) : Trunk P M where
  prod := A.prod
  see := A.see
  act := A.act
  sym := t.sym
  over := t.over

/-- Admits a coherent structure. -/
def Good (A : Chassis P M) : Prop :=
  ∃ t : A.Trim, (trunk t).Valid

variable {Q : Grade → Ac.{0}} {N : Grade → ℕ → Ac.{0}}
    {A : Chassis P M} {B : Chassis Q N} {I : Type}
    {P' : ∀ u, Ticket I (P u) (Q u)} {M' : ∀ u b, Ticket I (M u b) (N u b)}

theorem Good.desc (h : A.Good) (L : ∀ u, (P' u).Law) (J : ∀ u b, (M' u b).Law)
    (μ : ∀ {u v w} (p : PCut u v w),
      (P' u).Bi (P' v) (P' w) (A.prod p) (B.prod p))
    (ν : ∀ {u v w} (p : PCut u v w) {b} (g : .inr b ∈ v),
      (P' u).Bi (M' v b) (M' w b) (A.act p g) (B.act p g))
    (δ : ∀ {u : Grade} {b} (g : .inr b ∈ u),
      (M' u b).Un (P' u) (A.see g) (B.see g)) :
    B.Good := by
  obtain ⟨t,ht⟩ := h
  choose α αn αeq using
    fun {u v w uv vw uvw} (p : PCut u v uv) (q : PCut uv w uvw)
        (r : PCut v w vw) (s : PCut u vw uvw) =>
      Ticket.glue3 (L u) (L v) (L w)
        (fun F G H => (B.prod q).map ((B.prod p).map F G) H)
        (fun F G H => (B.prod s).map F ((B.prod r).map G H))
        (fun i j k a => (P' uvw).Ar
          ((μ q).put ((μ p).put i j) k) ((μ s).put i ((μ r).put j k))
          a (fun _ => (t.sym.assoc p q r s _ _ _).hom))
        (fun _ _ _ => by rw [BiAF.map_aid, BiAF.map_aid])
        (fun _ _ _ => by rw [BiAF.map_aid, BiAF.map_aid])
        (fun _ _ _ => (L uvw).iso _ _ (fun _ => t.sym.assoc p q r s _ _ _))
        (fun f g h e d =>
          (L _).ext
            ((L _).seq ((μ q).map ((μ p).map f g) h) d)
            ((L _).seq e ((μ s).map f ((μ r).map g h)))
            (fun _ => ht.coherent.assoc_nat p q r s _ _ _))
  choose β βn βeq using
    fun {u v w} (p : PCut u v w) =>
      Ticket.glue2 (L u) (L v)
        (B.prod p).map
        (fun F G => (B.prod p.flip).map G F)
        (fun i j a => (P' w).Ar ((μ p).put i j) ((μ p.flip).put j i)
          a (fun _ => (t.sym.braid p _ _).hom))
        (B.prod p).map_aid (fun _ _ => (B.prod p.flip).map_aid ..)
        (fun _ _ => (L w).iso _ _ (fun _ => t.sym.braid p _ _))
        (fun f g e d =>
          (L _).ext
            ((L _).seq ((μ p).map f g) d)
            ((L _).seq e ((μ p.flip).map g f))
            (fun _ => ht.coherent.braid_nat p _ _))
  let T : GrSym B.prod := ⟨α,β⟩
  have tn : T.Natural := ⟨αn,βn⟩
  let test : T.Test t.sym I :=
    { tag := fun {u} _ => (P' u).tag
      mul := fun p => fun _ => (μ p).put
      Ar := fun {u _ _ _ _ _} => (P' u).Ar }
  have tv : test.Valid :=
    { ext := fun a b => (L _).ext a b
      id := fun i => (L _).id i
      seq := fun a b => (L _).seq a b
      mul := fun p => fun _ => fun f g => (μ p).map f g
      braid := fun p => fun _ => βeq p
      assoc := fun p q r s => fun _ _ _ _ => αeq p q r s }
  have tc : T.Coherent :=
    tn.transfer ht.coherent fun _ _ _ _ =>
      ⟨I,test,tv,(L _).tagged _,(L _).tagged _,(L _).tagged _,(L _).tagged _⟩
  choose χ χn χeq using
    fun {u v w} (p : PCut u v w) {b} (g : .inr b ∈ v) =>
      Ticket.glue2 (L u) (J v b)
        (fun F G => (B.see (p.right g)).map ((B.act p g).map F G))
        (fun F G => (B.prod p).map F ((B.see g).map G))
        (fun i j a => (P' w).Ar
          ((δ (p.right g)).put ((ν p g).put i j))
          ((μ p).put i ((δ g).put j))
          a (fun _ => (t.over p g _ _).hom))
        (fun _ _ => by rw [BiAF.map_aid, AF.map_aid])
        (fun _ _ => by rw [AF.map_aid, BiAF.map_aid])
        (fun _ _ => (L w).iso _ _ (fun _ => t.over p g _ _))
        (fun f k e d =>
          (L _).ext
            ((L _).seq ((δ _).map ((ν p g).map f k)) d)
            ((L _).seq e ((μ p).map f ((δ _).map k)))
            (fun _ => ht.natural p g _ _))
  refine ⟨⟨T,χ⟩, tc, χn, ?_⟩
  intro u v w uv vw uvw p q r s b g X Y Z
  obtain ⟨x,⟨i⟩⟩ := (L _).tagged X
  obtain ⟨y,⟨j⟩⟩ := (L _).tagged Y
  obtain ⟨z,⟨k⟩⟩ := (J _ _).tagged Z
  choose f hf using fun n => ht.assoc p q r s g (x n) (y n) (z n)
  obtain ⟨F,hF⟩ := (J _ _).iso
    ((ν q g).put ((μ p).put i j) k)
    ((ν s (r.right g)).put i ((ν r g).put j k))
    f
  exact ⟨F, (L uvw).ext
    ((L _).seq ((δ (q.right g)).map hF)
      ((L _).seq (χeq s (r.right g) i _)
        ((μ s).map ((L _).id i) (χeq r g j k))))
    ((L _).seq (χeq q g ((μ p).put i j) k)
      (αeq p q r s i j ((δ g).put k)))
    hf⟩

end Chassis
end OAI.NumberTheory.Langlands.Fock
