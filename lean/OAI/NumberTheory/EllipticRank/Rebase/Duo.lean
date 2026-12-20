module
public import OAI.NumberTheory.EllipticRank.Rebase.Couple

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem join_pair {w v : κ.Wire} (A B : C.Zone w) (D E : C.Zone v) :
    (A ⊔ B).prod (D ⊔ E) = A.prod D ⊔ B.prod E := by
  ext x
  rw [Zone.mem_prod, Zone.mem_sup,Zone.mem_sup,Zone.mem_sup]
  constructor
  · rintro ⟨⟨a,ha,b,hb,e⟩,⟨c,hc,d,hd,f⟩⟩
    refine ⟨a.pair c, by simp [ha,hc], b.pair d, by simp [hb,hd], ?_⟩
    ext <;> simp [e,f]
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨p,q⟩ := Zone.mem_prod.mp ha
    obtain ⟨r,s⟩ := Zone.mem_prod.mp hb
    exact ⟨⟨_,p,_,r,by simp⟩,⟨_,q,_,s,by simp⟩⟩

variable {N D : C.Zone X.wire} {M E : C.Zone Y.wire}
variable {a : D ≤ N} {b : E ≤ M}
variable {r : Trace X (sheetObj X a)} {s : Trace Y (sheetObj Y b)}

theorem Anchor.prod (h : Anchor r L U) (j : Anchor s K V) :
    Anchor (X := X ×ₕ Y) (e := (sheetObj X a ×ₕ sheetObj Y b).le)
      (couple r s) (L.prod K) (U.prod V) where
  lo := by
    change L.zone.prod K.zone = U.zone.prod V.zone ⊓ D.prod E
    rw [h.lo,j.lo]
    ext; simp; tauto
  hi := by
    change N.prod M = U.zone.prod V.zone ⊔ D.prod E
    rw [h.hi,j.hi,join_pair]
  same {o x x'} := by
    refine match_couple.trans ?_
    rw [h.same,j.same]
    constructor
    · rintro ⟨⟨p,u,i,i',e,e'⟩,⟨q,v,k,k',f,f'⟩⟩
      refine ⟨p.pair q, ?_,?_,?_, ?_,?_⟩
      · change _ ∈ₕ U.zone.prod V.zone
        simp [u,v]
      · exact Zone.mem_prod.mpr ⟨by simpa,by simpa⟩
      · exact Zone.mem_prod.mpr ⟨by simpa,by simpa⟩
      · exact (El.pair_view p q i k).symm.trans (by rw [e,f,El.eta])
      · exact (El.pair_view (X := sheetObj X a) (Y := sheetObj Y b) p q i' k').symm.trans (by rw [e',f',El.eta])
    · rintro ⟨p,u,i,i',rfl,rfl⟩
      exact ⟨⟨_,(Zone.mem_prod.mp u).1,(Zone.mem_prod.mp i).1,(Zone.mem_prod.mp i').1,rfl,rfl⟩,
        ⟨_,(Zone.mem_prod.mp u).2,(Zone.mem_prod.mp i).2,(Zone.mem_prod.mp i').2,rfl,rfl⟩⟩

end OAI.NumberTheory.RankCircuits.Square
