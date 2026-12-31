module

public import OAI.NumberTheory.Langlands.AG.Mesh.CoherentEuler
public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.AG.Zero

/-!
# Resolving classes of complexes via the net
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

namespace WK

variable {P Q : WPerf X G.steps} {s : Set X.Pt} {C : CD G.net}

def netClass (s : Set X.Pt) (C : CD G.net) : WK s G.steps :=
  Classical.epsilon (fun y =>
    ∃ P : WPerf X G.steps, CD.Resolution P.net C ∧ ∃ p : P.Supp s, of P p = y)

set_option backward.isDefEq.respectTransparency.types false in
private def z (B D : CD G.net) : B ⟶ D :=
  ⟨fun _ => 0,fun _ => rel_ext fun x => by rw [comp_m,comp_m,zero_m,zero_m]; simp⟩

variable [MeshAPI k]

lemma of_net_eqv (h : G.CanNet) (p : P.Supp s) (q : Q.Supp s) {f : P.net ⟶ Q.net}
    (e : CD.Eqv f) : of P p = of Q q := by
  have t : WPerf.Triangle 0 P Q :=
    MeshAPI.triangle h ⟨z ..,f,z ..,fun _ x => nil_triangle (e x)⟩
  rw [of_triangle WPerf.supp_zero p q t,of_zero,zero_add]

lemma netClass_resolution (h : G.CanNet) (p : P.Supp s) (r : CD.Resolution P.net C) :
    netClass s C = of P p := by
  have hex : ∃ Q : WPerf X G.steps, CD.Resolution Q.net C ∧
      ∃ q : Q.Supp s, of Q q = netClass s C :=
    Classical.epsilon_spec (p := fun y =>
      ∃ Q : WPerf X G.steps, CD.Resolution Q.net C ∧ ∃ q : Q.Supp s, of Q q = y)
      ⟨of P p,P,r,p,rfl⟩
  obtain ⟨Q,r',q,t⟩ := hex
  obtain ⟨_,e⟩ := r'.eqv r
  exact t.symm.trans (of_net_eqv h q p e)

lemma netClass_net (h : G.CanNet) (p : P.Supp s) :
    netClass s P.net = of P p :=
  netClass_resolution h p (CD.resolution_self P.perf_net)

lemma netClass_acyclic (h : G.CanNet) (a : CD.Acyclic C) : netClass s C = 0 := by
  have r : CD.Resolution (0 : WPerf X G.steps).net C :=
    ⟨WPerf.perf_net _, z .., fun _ x n =>
      h_bij_zero _ (vanishes (fun _ => @Subsingleton.elim Unit _ _ _)) (a n x)⟩
  rw [netClass_resolution h WPerf.supp_zero r, of_zero]

lemma exists_net_resolution (h : G.CanNet)
    {ok : MD G.net → Prop} (w : Replete ok) (wet : ∀ {M}, ok M → M.Wet)
    (sup : ∀ {M}, ok M → M.NetSupp s)
    (c : CD.Good ok C) (r : ∀ ⦃A⦄ (x : G.net.pt A), (C.obj x).Res) :
    ∃ P : WPerf X G.steps, CD.Resolution P.net C ∧ P.Supp s := by
  obtain ⟨B,b,g,q⟩ := CD.exists_resolution r
  have okB := (q.good_of_replete w).mpr c
  have cart : B.Cart := MeshAPI.cart_cd h b (fun _ _ _ _ _ a f =>
    MeshFlatAPI.cart_of_h f (b _) (b _) (fun n => wet (okB.2 n) a f))
  obtain ⟨P,_,e⟩ := MeshAPI.cd_ext h b cart
  have r' : CD.Resolution P.net B := ⟨P.perf_net,_,e.qi⟩
  have okP := (e.qi.good_of_replete w).mpr okB
  exact ⟨P,r'.trans q,(MeshAPI.support h P s).mpr fun n => sup (okP.2 n)⟩

lemma additive_netClass (h : G.CanNet)
    {ok : MD G.net → Prop} (w : Replete ok) (wet : ∀ {M}, ok M → M.Wet)
    (sup : ∀ {M}, ok M → M.NetSupp s)
    (res : ∀ {M}, ok M → ∀ ⦃A⦄ (x : G.net.pt A), (single (M.obj x) 0).Res) :
    CD.Additive ok (netClass s) := by
  have lift {C : CD G.net} (c : CD.Good ok C) :=
    exists_net_resolution h w wet sup c (fun _ x => res_of_h
      (fun n => (single_shift_res ..).mpr (res (c.2 n) x)))
  refine ⟨netClass_acyclic h,?_,?_⟩
  · intro C D E c d e t
    obtain ⟨P,r,p⟩ := lift c
    obtain ⟨Q,u,q⟩ := lift d
    obtain ⟨R,v,l⟩ := lift e
    rw [netClass_resolution h p r,netClass_resolution h q u,netClass_resolution h l v]
    exact of_triangle _ _ _ (MeshAPI.triangle h (t.resolve r u v))
  · intro C D f c e
    obtain ⟨P,r,p⟩ := lift c
    rw [netClass_resolution h p r,netClass_resolution h p (r.trans e)]

end WK

end OAI.NumberTheory.Langlands.AG
