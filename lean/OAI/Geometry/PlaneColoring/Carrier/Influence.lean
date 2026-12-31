module

public import OAI.Geometry.PlaneColoring.Influence.Game.FrontierSquare

/-!
# Influence on a carrier

The home angle has a connected double cover over a compact set, and the other
angle has a continuous real lift there. Under the separation bounds in
`Carrier.LiftReq`, the compact set extends to a relatively clopen zone on
which the other angle still has a real lift.

The key step is `Influence.Game.influence`. A pair of colors that fails the
trace rule would give a coboundary relating the tests, contradicting the
change of hotness. `Carrier.LiftReq.influence` applies this result using the
comparison supplied by the carrier.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Influence.Game
open Set

variable {G : Game} {u v : G.V} {j : Color}

private theorem equivalent (c : u.i = v.i) (hj : j ∈ G.U) (d : j ≠ u.i)
    (firm : ∀ x, G.P.Firm x.t → bit x u = bit x v)
    (miss : ∀ x y, Prot x → Switch x y → x.i = u.i → y.i = j → bit x u = bit x v) :
    G.board.Equivalent (G.board.I u) (G.board.I v) := by
  have half (x y : G.V) (hx : Prot x) (e : Switch x y) (n : x.i ≠ y.i) :
      (G.s x.i y.i + G.s u.i j) * (bit x u - bit x v) = 0 := by
    by_cases h : x.i = u.i
    · by_cases k : y.i = j
      · rw [miss x y hx e h k, sub_self, mul_zero]
      · rw [← h, s_other x.mem y.mem hj n (by rw [h]; exact d.symm) k, neg_add_cancel, zero_mul]
    · have k : x.i ≠ v.i := by rwa [← c]
      rw [bit_distinct h, bit_distinct k, sub_self, mul_zero]
  refine ⟨fun x => G.s u.i j * (bit x u - bit x v), ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [firm x (G.P.center_firm hx.1), sub_self, mul_zero]
  · intro x y e
    dsimp only
    change I u x y - I v x y = _
    rcases e.edge with ride|sw
    · rw [ride.zero u, ride.zero v, ride.bit u, ride.bit v, sub_self, sub_self]
    by_cases n : x.i = y.i
    · obtain ⟨_,aa⟩ := G.P.edge_aa sw.edge n
      have a := firm _ (G.P.aa_firm aa)
      have b := firm _ (G.P.aa_firm (G.P.aa_symm aa))
      rw [I_congr a b, a,b, sub_self, sub_self, sub_self, sub_self]
    · have a := half x y e.src sw n
      have b := half y x e.tgt sw.symm (Ne.symm n)
      rw [s_rev y.mem x.mem (Ne.symm n)] at b
      rw [I_ne _ n, I_ne _ n]
      linear_combination a - b

private theorem traced (hu : G.board.Hot u) (hv : ¬G.board.Hot v)
    (g : gap u.a v.a < G.η) (c : u.i = v.i) (firm : ∀ f, G.P.Firm f → G.P.nu u.t f = G.P.nu v.t f)
    (hj : j ∈ G.U) (d : j ≠ u.i) :
    ∃ x y, Prot x ∧ Switch x y ∧ x.i = u.i ∧ y.i = j ∧ G.B.b x.t u.t ≠ G.B.b x.t v.t := by
  by_contra! miss
  refine hv ((equivalent c hj d ?_ ?_).hot.mp hu)
  · intro x hx
    apply bit_congr (near_congr g _)
    rw [G.B.symm x.t u.t, G.B.symm x.t v.t, G.B.firm_right hx, G.B.firm_right hx]
    exact firm _ hx
  · exact fun x y hx e i k => bit_congr (near_congr g (miss x y hx e i k))

theorem influence (G : Game) : G.C.Influence G.U G.X G.Γ G.h G.g G.η G.τ := by
  have proj := project G.closed_base G.continuous_pair G.hot_sub G.hot_compact G.hot_compl
  refine ⟨G.B, Prod.fst '' G.hot, ?_, G.hot_compact.image continuous_fst, ?_,
    proj.1, proj.2, ?_⟩
  · intro z hz
    obtain ⟨a,ha⟩ := G.obs_lift hz
    exact ⟨_,G.hot_obs ha,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (G.hot_sub hp).1
  · rintro _ ⟨p,hp,rfl⟩ z ⟨hz,out⟩ dh dg t t' e e' c firm j hj d
    obtain ⟨b,hb,g⟩ := lift_close p.2 (G.pair z)
    have g' : gap p.2 b < G.η := by
      rw [g,(G.hot_sub hp).2, Prod.dist_eq]
      exact max_lt dh dg
    let u : G.V := ⟨(p,t), G.hot_sub hp, e⟩
    let v : G.V := ⟨((z,b),t'), ⟨⟨⟨t',e'⟩,hz⟩,hb⟩, e'⟩
    have hu : G.board.Hot u := hot_iff.mp hp
    have hv : ¬G.board.Hot v := fun h => out ⟨v.site,hot_iff.mpr h,rfl⟩
    obtain ⟨x,y,hx,sw,i,k,n⟩ := traced hu hv g' c firm hj d
    exact ⟨_,hx.mem,_,_,x.act,sw.act,i,k,n⟩

end OAI.Geometry.PlaneColoring.Influence.Game

namespace OAI.Geometry.PlaneColoring

theorem Carrier.LiftReq.influence {P : Post} {C : Carrier P} {U X Γ h g η δ τ}
    (r : C.LiftReq U X Γ h g η δ) (pos : 0 < τ) (le : τ ≤ δ) :
    C.Influence U X Γ h g η τ := by
  obtain ⟨lift,hc,he⟩ := r.other
  obtain ⟨B,controls⟩ := C.compare pos r.compact.isClosed.isOpen_compl r.disjoint.symm.subset_compl_right
  exact Influence.Game.influence ⟨P,C,U,X,Γ,h,g,η,δ,r,lift,hc,he,τ,le,B,controls⟩

end OAI.Geometry.PlaneColoring
