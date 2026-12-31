module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.MountAPI.API
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Combined
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Compile

/-! Proof of the Script mounting theorem from the compiler theorem. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount

public theorem proveMount (h : CompilerAPI) : MountAPI := by
  intro R Good n _ T p B E D P _ _ _ _ _ b C _ Y good hp hD mass pin hj pre
  have ht : Join.Translations b Y := by
    intro i d hd
    obtain ⟨S,_,f,_,_,_,h,_⟩ := pre 1 one_pos
    obtain ⟨x,hx,y,hxy,hy⟩ := h i d ((mass d).symm.trans hd)
    exact ⟨_,_,by rw [← map_mul, hxy, map_one], by rw [← map_mul, mul_comm, hxy, map_one],
      hx, hy⟩
  obtain ⟨m⟩ := hj ht (Fin n)
  apply h hp.layout (zero_le_one.trans hD)
  intro N hN
  apply combined _ m.meet (good m.D m.region) hp hD hN pin (pre N hN)
    m.word (fun _ _ => m.word_shifts) m.ink m.mark (fun i _ _ => m.mark_shifts i)
    (fun _ _ hy i x => (m.commute_word i x hy).symm) (fun i j _ x => m.commute i x j)
  intro d
  simp [m.length, Join.jointVol, Join.Yvol, volume, Poles.vol,
    finprod_eq_prod_of_fintype, Join.Piers.size, mass]

public theorem mount : MountAPI := by
  exact proveMount compile

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount
