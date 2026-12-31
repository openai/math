module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.LiveRide
public import OAI.NumberTheory.Langlands.Orch.Camera
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# A driver

A strengthened ride, exhibiting coherence via edges. Live ride lifts
to driver in a clear camera.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.CategoryTheory DG Filter
open scoped Ac

variable {G : Graph} {N C D E : Ac.{0}} [Tensor N] {M : Type} [Category* M]

structure DG.Graph.Carriage.Driver (r : G.Carriage N) (v : G.Trace D) (s : Orch D N) where
  go (x a) : IsoA (s.obj a (v.obj x)) (v.obj (r.sit x a))
  edge {x y} (e : G.edge x y) (a) :
    (s.obj a).map (v.say e) ≫ₐ (go y a).hom =
      (go x a).hom ≫ₐ v.say (r.edge e a)
  push (x) {a b} (f : Mor a b) :
    (s.map f).app _ ≫ₐ (go x b).hom =
      (go x a).hom ≫ₐ v.say (r.push x f)
  unit (x) : ∃ e : G.edge (r.sit x (tUnit _)) x,
    (go x (tUnit _)).hom ≫ₐ v.say e = (s.unit.app _).hom
  assoc (x a b) : ∃ e : G.edge (r.sit (r.sit x a) b) (r.sit x (a ⊗ₒ b)),
      (s.obj b).map (go x a).hom ≫ₐ
        (go (r.sit x a) b).hom ≫ₐ v.say e =
      ((s.assoc a b).app _).hom ≫ₐ (go x (a ⊗ₒ b)).hom

namespace Orch.Camera

variable {V : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Roll G M C} {F : AF C E} {r : G.Carriage N}
    {s : Orch D N} {t : Orch E N} {good : t.Sound}
    {c : Camera s t M} {v : G.Trace D}

structure Match (c : Camera s t M) (v : G.Trace D) (V : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Roll G M C) (F : AF C E) where
  live (x) : ∀ᶠ p in c.high, V.live x p
  ok (x p) : V.live x p → c.ok p (v.obj x)
  via (x p) : V.live x p → IsoA (c.obs p (v.obj x)) (F (V.obj x p))
  ray {p q} (a : c.test p q) : ∃ f : p ⟶ q, ∀ x hp hq,
    (c.ray a).app (v.obj x) ≫ₐ (via x q hq).hom =
      (via x p hp).hom ≫ₐ F.map (V.map x f)
  seat {x y} (e : G.edge x y) (p hx hy) :
    (c.obs p).map (v.say e) ≫ₐ (via y p hy).hom =
      (via x p hx).hom ≫ₐ F.map (V.stroke e p)

namespace Match
variable (m : c.Match v V F) (h : c.Clear)
    (rider : V.LiveRide r F (t.action good))

include h rider
set_option backward.isDefEq.respectTransparency.types false in
lemma one (x a) : ∃ g : IsoA (s.obj a (v.obj x)) (v.obj (r.sit x a)),
    ∀ p hx hy,
      (c.obs p).map g.hom ≫ₐ (m.via _ p hy).hom =
        ((c.bridge p).go a (v.obj x)).hom ≫ₐ
        (t.obj a).map (m.via x p hx).hom ≫ₐ (rider.go x a p hx hy).hom := by
  let y := r.sit x a
  let u p hx hy := ((c.bridge p).go a (v.obj x)).trans
    (((t.obj a).iso (m.via x p hx)).trans ((rider.go x a p hx hy).trans (m.via y p hy).symm))
  have sq p hx hy : (u p hx hy).hom ≫ₐ (m.via y p hy).hom =
      ((c.bridge p).go a (v.obj x)).hom ≫ₐ
      (t.obj a).map (m.via x p hx).hom ≫ₐ (rider.go x a p hx hy).hom := by
    simp [u,Mor.seq_assoc]
    erw [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  obtain ⟨g,w⟩ := h.lift _ ((m.live x).and (m.live y))
    (fun p l => h.ok_actor p a _ (m.ok x p l.1)) (fun p l => m.ok y p l.2)
    (fun p l => u p l.1 l.2) (by
      intro p q f ip iq
      obtain ⟨k,e⟩ := m.ray f
      apply (m.via y q iq.2).hom_isIso.cancel_right.mp
      have nt := rider.ray x a k ip.1 iq.1 ip.2 iq.2
      rw [action_aid] at nt
      erw [Mor.seq_assoc,sq,raₐ% h.ray_act,← raₐ% AF.map_seq,
          e x ip.1 iq.1,raₐ% AF.map_seq,nt,
          Mor.seq_assoc (u p _ _).hom,e y ip.2 iq.2,raₐ% sq]
      rfl)
  exact ⟨g,fun p hx hy => by rw [w p ⟨hx,hy⟩]; exact sq p hx hy⟩


include m
set_option backward.isDefEq.respectTransparency.types false in
lemma lift : Nonempty (r.Driver v s) := by
  choose g w using m.one h rider
  have l x : c.Lit (v.obj x) := (m.live x).mono (m.ok x)
  refine ⟨⟨g,?_,?_,?_,?_⟩⟩
  · intro x y e a
    apply h.sharp _ _ (h.lit (l _) _) (l _)
    filter_upwards [m.live x,m.live y,m.live (r.sit x a),m.live (r.sit y a)]
      with p hx hy ix iy
    apply (m.via _ p iy).hom_isIso.cancel_right.mp
    have nt := rider.edge e a p hx hy ix iy
    rw [action_aid] at nt
    erw [AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,
      m.seat _ _ ix iy,w y a p hy iy, raₐ% w x a p hx ix,
      raₐ% Bridge.go_obj,← raₐ% AF.map_seq,m.seat _ p hx hy,
      raₐ% AF.map_seq,nt]
    rfl
  · intro x a b f
    apply h.sharp _ _ (h.lit (l _) _) (l _)
    filter_upwards [m.live x,m.live (r.sit x a),m.live (r.sit x b)] with p hx ix iy
    apply (m.via _ p iy).hom_isIso.cancel_right.mp
    have nt := rider.push x f p hx ix iy
    rw [action_aid_left] at nt
    erw [AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,
      m.seat _ _ ix iy,w x b p hx iy, raₐ% w x a p hx ix,
      raₐ% Bridge.go_map,← raₐ% (t.map f).natural,nt]
    rfl
  · intro x
    obtain ⟨e,nt⟩ := rider.unit x
    refine ⟨e, h.sharp _ _ (h.lit (l _) _) (l _) ?_⟩
    filter_upwards [m.live x,m.live (r.sit x (tUnit _))] with p hx ix
    apply (m.via _ p hx).hom_isIso.cancel_right.mp
    erw [AF.map_seq,Mor.seq_assoc,m.seat _ p ix hx,raₐ% w x _ p hx ix,
      nt,Bridge.go_unit,Mor.seq_assoc]
    congr 1
    exact t.unit.hom.natural _
  · intro x a b
    obtain ⟨e,nt⟩ := rider.assoc x a b
    refine ⟨e,h.sharp _ _ (h.lit (h.lit (l _) _) _) (l _) ?_⟩
    filter_upwards [m.live x,m.live (r.sit x a),m.live (r.sit (r.sit x a) b),
      m.live (r.sit x (a ⊗ₒ b))] with p hx ix iy iz
    apply (m.via _ p iz).hom_isIso.cancel_right.mp
    specialize nt p hx ix iy iz
    rw [action_aid] at nt
    erw [AF.map_seq,AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,
        m.seat _ p iy iz,w _ _ p hx iz,raₐ% w _ _ p ix iy,
        raₐ% Bridge.go_assoc,raₐ% Bridge.go_obj,
        ← raₐ% AF.map_seq,w x a p hx ix,raₐ% AF.map_seq,
        raₐ% AF.map_seq,nt]
    congr 2
    have e' := (t.assoc a b).hom.natural (m.via x p hx).hom
    exact (raₐ% e') _

end Match
end Orch.Camera
end OAI.NumberTheory.Langlands
